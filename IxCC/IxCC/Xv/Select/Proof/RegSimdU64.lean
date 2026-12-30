import IxCC.Xv.Select.RegSimdU64
import IxCC.Xv.Select.Proof.RegSimdCommon
import IxCC.X86.MemWord
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Soundness of Certified 2-Lane `u64` SSE2 SLP Vectorization (`Xv.Select.Proof.RegSimdU64`)

Proves:
1. 2-lane `Row2` / `Vec128` / 64-bit memory & `LaneDagU64` algebra (`vecBinOp_ofWords`,
   `read64_write64_self`, `write128_read64_lane`, `mkBin_spec`).
2. `LayoutU64` invariants, wraparound-safe non-overlap arithmetic (`dstRegionDisjointU64_of_guard`),
   and single/multi-source guard execution (`guardInstsU64_exec`, `guardTermU64_exec`).
3. Scalar `u64` instruction inversions, symbolic scalar/vector validation soundness
   (`validateU64Slice_sound`), and whole-function/whole-program lockstep simulation
   (`optFunc_spec`, `optProgram_eval_eq`, `optProgram_sim : Sem.Sim Eq id`).
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.Proof.RegSimdU64

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.X86.Table (vecAdd64)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.Proof.RegSimd
open IxCC.Xv.Select.Proof.RegSimdMulti
open IxCC.Xv.Select.RegSimd hiding hasCandidate optFunc optProgram
open IxCC.Xv.Select.RegSimdMulti hiding hasCandidate optFunc optProgram
open IxCC.Xv.Select.RegSimdU64

/-! ## 1. `Row2`, `Vec128`, 64-bit memory & `LaneDagU64` algebra -/

theorem Row2.get_ofFn {α : Type} (f : Fin 2 → α) (i : Fin 2) :
    (Row2.ofFn f).get i = f i := by
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ => rfl

theorem Row2.get_replicate {α : Type} (x : α) (i : Fin 2) :
    (Row2.replicate x).get i = x := by
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ => rfl

theorem Row2.get_set {α : Type} (r : Row2 α) (i j : Fin 2) (x : α) :
    (r.set i x).get j = if j = i then x else r.get j := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ => rfl

theorem Row2.allBool_iff (r : Row2 Bool) :
    r.allBool = true ↔ ∀ i : Fin 2, r.get i = true := by
  rcases r with ⟨a, b⟩
  constructor
  · intro h i
    simp only [Row2.allBool, Bool.and_eq_true] at h
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact h.1
    | 1, _ => exact h.2
  · intro h
    simp only [Row2.allBool, Bool.and_eq_true]
    exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩

theorem Row2.beq_iff (a b : Row2 Nat) :
    (a == b) = true ↔ ∀ i : Fin 2, a.get i = b.get i := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  have hdef : (Row2.mk a0 a1 == Row2.mk b0 b1) = (a0 == b0 && a1 == b1) := rfl
  rw [hdef, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · intro ⟨h0, h1⟩ i; rcases i with ⟨i, hi⟩
    match i, hi with | 0, _ => exact h0 | 1, _ => exact h1
  · intro h; exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩

private theorem u64_eq_of_testBit {a b : Word}
    (h : ∀ k < 64, a.toNat.testBit k = b.toNat.testBit k) : a = b := by
  apply u64_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 64
  · exact h k hk
  · have ha : a.toNat < 2 ^ k := Nat.lt_of_lt_of_le (u64_lt a) (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : b.toNat < 2 ^ k := Nat.lt_of_lt_of_le (u64_lt b) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

private theorem vec128_eq_of_lo_hi {u v : Vec128} (h0 : u.lo = v.lo) (h1 : u.hi = v.hi) : u = v := by
  rw [← Vec128.ofWords_lo_hi u, ← Vec128.ofWords_lo_hi v, h0, h1]

private theorem testBit_ofWords (l h : Word) {k : Nat} (hk : k < 128) :
    (Vec128.ofWords l h).toNat.testBit k =
      if k < 64 then l.toNat.testBit k else h.toNat.testBit (k - 64) := by
  have hl := u64_lt l; have hh := u64_lt h
  have hlt : l.toNat + h.toNat * 2 ^ 64 < 2 ^ 128 := by
    calc l.toNat + h.toNat * 2 ^ 64
        < 2 ^ 64 + h.toNat * 2 ^ 64 := Nat.add_lt_add_right hl _
      _ = (h.toNat + 1) * 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ hh
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  simp only [Vec128.ofWords, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  by_cases hk64 : k < 64
  · simp only [hk64, ↓reduceIte]
    have hmod : (l.toNat + h.toNat * 2 ^ 64) % 2 ^ 64 = l.toNat := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    have h1 := congrArg (fun n => n.testBit k) hmod
    rw [Nat.testBit_mod_two_pow] at h1
    simpa [hk64] using h1
  · simp only [hk64, ↓reduceIte]
    have hdiv : (l.toNat + h.toNat * 2 ^ 64) / 2 ^ 64 = h.toNat := by
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hl, Nat.zero_add]
    have h1 := congrArg (fun n => n.testBit (k - 64)) hdiv
    rw [Nat.testBit_div_two_pow, show (k - 64) + 64 = k by omega] at h1
    exact h1

theorem ofWords_zero : Vec128.ofWords 0 0 = 0 := by
  apply BitVec.eq_of_toNat_eq; simp [Vec128.ofWords]

theorem vecBinOp_ofWords {op : X86.VecBinOp} {bop : U64BinOp}
    (h : U64BinOp.ofVecBinOp? op = some bop) (a b : Row2 Word) :
    op.apply (Vec128.ofWords a.lo a.hi) (Vec128.ofWords b.lo b.hi) =
      Vec128.ofWords (bop.eval a.lo b.lo) (bop.eval a.hi b.hi) := by
  cases op <;> simp only [U64BinOp.ofVecBinOp?, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  · -- pxor
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    simp only [X86.VecBinOp.apply]
    by_cases hk : k < 128
    · simp only [BitVec.toNat_xor, Nat.testBit_xor, testBit_ofWords _ _ hk, U64BinOp.eval]
      by_cases hk64 : k < 64 <;> simp [hk64, UInt64.toNat_xor, Nat.testBit_xor]
    · have h1 : (Vec128.ofWords a.lo a.hi ^^^ Vec128.ofWords b.lo b.hi).toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (Vec128.ofWords (U64BinOp.xor.eval a.lo b.lo) (U64BinOp.xor.eval a.hi b.hi)).toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  · -- por
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    simp only [X86.VecBinOp.apply]
    by_cases hk : k < 128
    · simp only [BitVec.toNat_or, Nat.testBit_or, testBit_ofWords _ _ hk, U64BinOp.eval]
      by_cases hk64 : k < 64 <;> simp [hk64, UInt64.toNat_or, Nat.testBit_or]
    · have h1 : (Vec128.ofWords a.lo a.hi ||| Vec128.ofWords b.lo b.hi).toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (Vec128.ofWords (U64BinOp.or.eval a.lo b.lo) (U64BinOp.or.eval a.hi b.hi)).toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  · -- pand
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    simp only [X86.VecBinOp.apply]
    by_cases hk : k < 128
    · simp only [BitVec.toNat_and, Nat.testBit_and, testBit_ofWords _ _ hk, U64BinOp.eval]
      by_cases hk64 : k < 64 <;> simp [hk64, UInt64.toNat_and, Nat.testBit_and]
    · have h1 : (Vec128.ofWords a.lo a.hi &&& Vec128.ofWords b.lo b.hi).toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (Vec128.ofWords (U64BinOp.and.eval a.lo b.lo) (U64BinOp.and.eval a.hi b.hi)).toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  · -- paddq
    simp [X86.VecBinOp.apply, vecAdd64, U64BinOp.eval]

theorem u64_bin_comm (op : U64BinOp) (a b : Word) : op.eval a b = op.eval b a := by
  cases op with
  | add => exact UInt64.add_comm a b
  | xor => exact u64_eq (by simp [U64BinOp.eval, UInt64.toNat_xor, Nat.xor_comm])
  | or  => exact u64_eq (by simp [U64BinOp.eval, UInt64.toNat_or, Nat.or_comm])
  | and => exact u64_eq (by simp [U64BinOp.eval, UInt64.toNat_and, Nat.and_comm])

theorem truncate_w64 (w : Word) : Width.w64.truncate w = w := by
  apply u64_eq
  simp only [Width.truncate, Width.mask, UInt64.toNat_and]
  rw [show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (u64_lt w)]

theorem rangeAllowed_16_of_2x8 {P : Word → Bool} {a : Word}
    (h0 : Memory.rangeAllowed P a 8 = true)
    (h1 : Memory.rangeAllowed P (a + 8) 8 = true) :
    Memory.rangeAllowed P a 16 = true := by
  rw [rangeAllowed_iff] at h0 h1 ⊢
  intro i hi
  by_cases hi8 : i < 8
  · exact h0 i hi8
  · have h := h1 (i - 8) (by omega)
    rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add] at h
    simpa [show 8 + (i - 8) = i by omega] using h

theorem read_w64_iff {mem : Memory} {a v : Word} :
    mem.read? .w64 a = .ok v ↔ Memory.rangeAllowed mem.readable a 8 = true ∧ v = mem.read64 a := by
  unfold Memory.read? Memory.read64
  by_cases h : Memory.rangeAllowed mem.readable a 8 = true
  · simp [h, Width.bytes, eq_comm]
  · simp [h, Width.bytes]

theorem write_w64_iff {mem mem' : Memory} {a v : Word} :
    mem.write? .w64 a v = .ok mem' ↔
      Memory.rangeAllowed mem.writable a 8 = true ∧ mem' = mem.write64 a v := by
  unfold Memory.write? Memory.write64
  by_cases h : Memory.rangeAllowed mem.writable a 8 = true
  · simp [h, Width.bytes, eq_comm]
  · simp [h, Width.bytes]

theorem read64_write64_self (mem : Memory) (a v : Word) :
    (mem.write64 a v).read64 a = v := by
  apply u64_eq_of_testBit; intro k hk
  have hbyte := readLittle_byte (mem.write64 a v) a 8 (by omega) (k / 8) (by omega)
  have hwin : (mem.write64 a v).bytes (a + UInt64.ofNat (k / 8)) = (v >>> UInt64.ofNat (8 * (k / 8))).toUInt8 :=
    writeLittle_bytes_in mem a v (n := 8) (by omega) (by omega)
  have hwinNat : ((mem.write64 a v).bytes (a + UInt64.ofNat (k / 8))).toNat =
      (v.toNat / 2 ^ (8 * (k / 8))) % 256 := by
    rw [hwin, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega : 8 * (k / 8) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * (k / 8) < 64), Nat.shiftRight_eq_div_pow]
  have hdiv : ((((mem.write64 a v).read64 a).toNat / 2 ^ (8 * (k / 8))) % 256) =
      (v.toNat / 2 ^ (8 * (k / 8))) % 256 := by
    simp only [Memory.read64, Memory.read, Width.bytes]
    rw [hbyte, hwinNat]
  have hbit := congrArg (fun n => n.testBit (k % 8)) hdiv
  rw [show (256 : Nat) = 2 ^ 8 by decide,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at hbit
  simp only [show k % 8 < 8 by omega, decide_true, Bool.true_and,
    show k % 8 + 8 * (k / 8) = k by omega] at hbit
  exact hbit

theorem read64_write64_disjoint (mem : Memory) (a b v : Word)
    (hdisj : ∀ i < 8, ∀ j < 8, b + UInt64.ofNat i ≠ a + UInt64.ofNat j) :
    (mem.write64 a v).read64 b = mem.read64 b := by
  simp only [Memory.read64, Memory.read, Memory.write64, Memory.write, Width.bytes]
  apply readLittle_congr; intro i hi
  exact writeLittle_bytes_other mem a v 8 (fun j hj => hdisj i hi j hj)

theorem read64_bytes_eq {m1 m2 : Memory} {a : Word}
    (h : m1.read64 a = m2.read64 a) :
    ∀ k < 8, m1.bytes (a + UInt64.ofNat k) = m2.bytes (a + UInt64.ofNat k) := by
  intro k hk
  have h1 := readLittle_byte m1 a 8 (by omega) k hk
  have h2 := readLittle_byte m2 a 8 (by omega) k hk
  simp only [Memory.read64, Memory.read, Width.bytes] at h
  apply u8_eq; rw [← h1, ← h2, h]

theorem write128_read64_lane (mem : Memory) (a : Word) (v : Row2 Word) (l : Fin 2) :
    (mem.write128 a (Vec128.ofWords v.lo v.hi)).read64 (a + UInt64.ofNat (8 * l.val)) = v.get l := by
  have hw : mem.write128 a (Vec128.ofWords v.lo v.hi) = (mem.write64 a v.lo).write64 (a + 8) v.hi := by
    simp [Memory.write128]
  rw [hw]
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ =>
      have ha0 : a + UInt64.ofNat (8 * 0) = a := by simp
      rw [ha0]
      change ((mem.write64 a v.lo).write64 (a + 8) v.hi).read64 a = v.lo
      rw [read64_write64_disjoint]
      · exact read64_write64_self mem a v.lo
      · intro i hi j hj heq
        have heq' : a + UInt64.ofNat i = a + UInt64.ofNat (8 + j) := by
          rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add] at heq
          exact heq
        have h1 : UInt64.ofNat i = UInt64.ofNat (8 + j) := by
          have := congrArg (· - a) heq'
          simpa [UInt64.add_comm a, UInt64.add_sub_cancel] using this
        have h2 := congrArg UInt64.toNat h1
        simp only [UInt64.toNat_ofNat'] at h2; omega
  | 1, _ =>
      have ha1 : a + UInt64.ofNat (8 * 1) = a + 8 := rfl
      rw [ha1]
      exact read64_write64_self (mem.write64 a v.lo) (a + 8) v.hi

theorem write128_read64_disjoint (mem : Memory) (a b : Word) (v : Vec128)
    (hdisj : ∀ i < 8, ∀ j < 16, b + UInt64.ofNat i ≠ a + UInt64.ofNat j) :
    (mem.write128 a v).read64 b = mem.read64 b := by
  simp only [Memory.read64, Memory.read, Width.bytes]
  apply readLittle_congr; intro i hi
  exact write128_bytes_other mem a v fun j hj => hdisj i hi j hj

theorem lane64_disjoint_same_row (rowAddr : Word) {l1 l2 : Fin 2} (hne : l1 ≠ l2) :
    ∀ i < 8, ∀ j < 8,
      rowAddr + UInt64.ofNat (8 * l1.val) + UInt64.ofNat i ≠
      rowAddr + UInt64.ofNat (8 * l2.val) + UInt64.ofNat j := by
  intro i hi j hj heq
  rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add] at heq
  have h1 : UInt64.ofNat (8 * l1.val + i) = UInt64.ofNat (8 * l2.val + j) := by
    have := congrArg (· - rowAddr) heq
    simpa [UInt64.add_comm rowAddr, UInt64.add_sub_cancel] using this
  have h2 := congrArg UInt64.toNat h1
  simp only [UInt64.toNat_ofNat'] at h2
  have hl1 := l1.isLt; have hl2 := l2.isLt
  have : l1.val = l2.val := by omega
  exact hne (Fin.ext this)

/-! ### `LaneDagU64` soundness -/

instance {α : Type} [BEq α] [LawfulBEq α] : LawfulBEq (Row2 α) where
  eq_of_beq {a b} h := by
    cases a; cases b
    have h' : (_ == _ && _ == _) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rw [h'.1, h'.2]
  rfl {a} := by
    cases a with | mk lo hi =>
    change (lo == lo && hi == hi) = true; simp

instance : LawfulBEq U64BinOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq LaneNodeU64 where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | cases h | simp only [BEq.beq] at h
    · exact congrArg LaneNodeU64.init (beq_iff_eq.1 h)
    · rfl
    · have h' : (_ == _ && (_ == _ && _ == _)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2.1, h'.2.2]
  rfl {a} := by
    cases a with
    | init x => change (x == x) = true; simp
    | zero => rfl
    | bin op x y => change (op == op && (x == x && y == y)) = true; simp

def DagWfU64 (dag : LaneDagU64) : Prop :=
  ∀ i (hi : i < dag.size),
    match dag[i]'hi with
    | .init _ => True
    | .zero => True
    | .bin _ a b => a < i ∧ b < i

structure DagExtU64 (d1 d2 : LaneDagU64) : Prop where
  le : d1.size ≤ d2.size
  agree : ∀ i (hi : i < d1.size), d2[i]'(Nat.lt_of_lt_of_le hi le) = d1[i]'hi

theorem DagExtU64.refl (d : LaneDagU64) : DagExtU64 d d := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem DagExtU64.trans {d1 d2 d3 : LaneDagU64} (h1 : DagExtU64 d1 d2) (h2 : DagExtU64 d2 d3) :
    DagExtU64 d1 d3 :=
  ⟨Nat.le_trans h1.le h2.le, fun i hi =>
    (h2.agree i (Nat.lt_of_lt_of_le hi h1.le)).trans (h1.agree i hi)⟩

def evalDagU64 (dag : LaneDagU64) (init : Nat → Word) (id : Nat) : Word :=
  if h : id < dag.size then
    match dag[id]'h with
    | .init idx => init idx
    | .zero => 0
    | .bin op a b =>
        if a < id then
          if b < id then
            op.eval (evalDagU64 dag init a) (evalDagU64 dag init b)
          else 0
        else 0
  else 0
termination_by id

theorem evalDagU64_eq_node {dag : LaneDagU64} (hwf : DagWfU64 dag) (init : Nat → Word)
    {id : Nat} (hlt : id < dag.size) :
    evalDagU64 dag init id =
      match dag[id]'hlt with
      | .init idx => init idx
      | .zero => 0
      | .bin op a b => op.eval (evalDagU64 dag init a) (evalDagU64 dag init b) := by
  have hstep : evalDagU64 dag init id =
      if h : id < dag.size then
        match dag[id]'h with
        | .init idx => init idx
        | .zero => 0
        | .bin op a b =>
            if a < id then
              if b < id then op.eval (evalDagU64 dag init a) (evalDagU64 dag init b) else 0
            else 0
      else 0 := by conv => lhs; unfold evalDagU64
  rw [hstep, dite_eq_left_of_eq_true (eq_true hlt)]
  have hwfI := hwf id hlt
  cases hnd : dag[id]'hlt with
  | init _ => rfl
  | zero => rfl
  | bin op a b =>
      rw [hnd] at hwfI
      simp only [hwfI.1, hwfI.2, ↓reduceIte]

theorem evalDagU64_ext {d1 d2 : LaneDagU64} (hwf1 : DagWfU64 d1) (hwf2 : DagWfU64 d2)
    (hext : DagExtU64 d1 d2) (init : Nat → Word) :
    ∀ id < d1.size, evalDagU64 d2 init id = evalDagU64 d1 init id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind n ih =>
      intro hlt
      have hlt2 : n < d2.size := Nat.lt_of_lt_of_le hlt hext.le
      rw [evalDagU64_eq_node hwf2 init hlt2, evalDagU64_eq_node hwf1 init hlt, hext.agree n hlt]
      have hwfN := hwf1 n hlt
      cases hnd : d1[n]'hlt with
      | init _ => rfl
      | zero => rfl
      | bin op a b =>
          rw [hnd] at hwfN
          dsimp only
          rw [ih a hwfN.1 (Nat.lt_trans hwfN.1 hlt), ih b hwfN.2 (Nat.lt_trans hwfN.2 hlt)]

theorem intern_spec {dag : LaneDagU64} (hwf : DagWfU64 dag) (node : LaneNodeU64)
    (hnodeWf : match node with | .init _ => True | .zero => True | .bin _ a b => a < dag.size ∧ b < dag.size) :
    ∃ (hlt : (dag.intern node).1 < (dag.intern node).2.size),
      DagWfU64 (dag.intern node).2 ∧ DagExtU64 dag (dag.intern node).2 ∧
      (dag.intern node).2[(dag.intern node).1]'hlt = node := by
  unfold LaneDagU64.intern
  cases hf : dag.findIdx? (· == node) with
  | some id =>
      obtain ⟨hlt, hbeq, _⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
      exact ⟨hlt, hwf, DagExtU64.refl dag, beq_iff_eq.1 hbeq⟩
  | none =>
      have hwf' : DagWfU64 (dag.push node) := by
        intro i hi
        by_cases hlt : i < dag.size
        · rw [Array.getElem_push_lt hlt]; exact hwf i hlt
        · have heq : i = dag.size := by simp at hi; omega
          subst heq
          rw [Array.getElem_push_eq]; exact hnodeWf
      have hext : DagExtU64 dag (dag.push node) :=
        ⟨by simp, fun i hi => Array.getElem_push_lt hi⟩
      exact ⟨by simp, hwf', hext, by simp⟩

theorem mkZero_spec {dag : LaneDagU64} (hwf : DagWfU64 dag) (init : Nat → Word) :
    let res := dag.mkZero
    res.1 < res.2.size ∧ DagWfU64 res.2 ∧ DagExtU64 dag res.2 ∧
    evalDagU64 res.2 init res.1 = 0 := by
  obtain ⟨hlt, hwf', hext, hnd⟩ := intern_spec hwf .zero trivial
  refine ⟨hlt, hwf', hext, ?_⟩
  change evalDagU64 (dag.intern .zero).2 init (dag.intern .zero).1 = 0
  rw [evalDagU64_eq_node hwf' init hlt, hnd]

theorem mkBin_spec {dag : LaneDagU64} (hwf : DagWfU64 dag) (op : U64BinOp) {a b : Nat}
    (ha : a < dag.size) (hb : b < dag.size) (init : Nat → Word) :
    let res := dag.mkBin op a b
    res.1 < res.2.size ∧ DagWfU64 res.2 ∧ DagExtU64 dag res.2 ∧
    evalDagU64 res.2 init res.1 = op.eval (evalDagU64 dag init a) (evalDagU64 dag init b) := by
  unfold LaneDagU64.mkBin
  by_cases hle : a ≤ b
  · simp only [hle, ↓reduceIte]
    obtain ⟨hlt, hwf', hext, hnd⟩ := intern_spec hwf (.bin op a b) ⟨ha, hb⟩
    refine ⟨hlt, hwf', hext, ?_⟩
    rw [evalDagU64_eq_node hwf' init hlt, hnd]
    dsimp only
    rw [evalDagU64_ext hwf hwf' hext init a ha, evalDagU64_ext hwf hwf' hext init b hb]
  · simp only [hle, ↓reduceIte]
    obtain ⟨hlt, hwf', hext, hnd⟩ := intern_spec hwf (.bin op b a) ⟨hb, ha⟩
    refine ⟨hlt, hwf', hext, ?_⟩
    rw [evalDagU64_eq_node hwf' init hlt, hnd]
    dsimp only
    rw [evalDagU64_ext hwf hwf' hext init b hb, evalDagU64_ext hwf hwf' hext init a ha,
        u64_bin_comm]

theorem initDagU64_spec (numDst srcC src2C src3C : Nat) (init : Nat → Word) :
    let res := initDagU64 numDst srcC src2C src3C
    DagWfU64 res.1 ∧
    res.1.size = 2 * numDst + srcC + src2C + src3C ∧
    res.2.1.size = numDst ∧
    res.2.2.1.size = srcC ∧
    res.2.2.2.1.size = src2C ∧
    res.2.2.2.2.size = src3C ∧
    (∀ r (hr : r < numDst) (l : Fin 2),
      (res.2.1[r]'(by simp [res, initDagU64]; exact hr)).get l < res.1.size ∧
      evalDagU64 res.1 init ((res.2.1[r]'(by simp [res, initDagU64]; exact hr)).get l) = init (2 * r + l.val)) ∧
    (∀ k (hk : k < srcC),
      res.2.2.1[k]'(by simp [res, initDagU64]; exact hk) < res.1.size ∧
      evalDagU64 res.1 init (res.2.2.1[k]'(by simp [res, initDagU64]; exact hk)) = init (2 * numDst + k)) ∧
    (∀ k (hk : k < src2C),
      res.2.2.2.1[k]'(by simp [res, initDagU64]; exact hk) < res.1.size ∧
      evalDagU64 res.1 init (res.2.2.2.1[k]'(by simp [res, initDagU64]; exact hk)) = init (2 * numDst + srcC + k)) ∧
    (∀ k (hk : k < src3C),
      res.2.2.2.2[k]'(by simp [res, initDagU64]; exact hk) < res.1.size ∧
      evalDagU64 res.1 init (res.2.2.2.2[k]'(by simp [res, initDagU64]; exact hk)) = init (2 * numDst + srcC + src2C + k)) := by
  dsimp only [initDagU64]
  have hwf : DagWfU64 (Array.ofFn (n := 2 * numDst + srcC + src2C + src3C) fun i => .init i.val) := by
    intro i hi; simp
  refine ⟨hwf, by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro r hr l
    rcases l with ⟨l, hl⟩
    match l, hl with
    | 0, _ =>
        have hlt : 2 * r < 2 * numDst + srcC + src2C + src3C := by omega
        refine ⟨by simp [Row2.get]; omega, ?_⟩
        rw [Array.getElem_ofFn]; dsimp only [Row2.get]
        rw [evalDagU64_eq_node hwf init (by simp; exact hlt)]; simp
    | 1, _ =>
        have hlt : 2 * r + 1 < 2 * numDst + srcC + src2C + src3C := by omega
        refine ⟨by simp [Row2.get]; omega, ?_⟩
        rw [Array.getElem_ofFn]; dsimp only [Row2.get]
        rw [evalDagU64_eq_node hwf init (by simp; exact hlt)]; simp
  · intro k hk
    have hlt : 2 * numDst + k < 2 * numDst + srcC + src2C + src3C := by omega
    refine ⟨by simp; omega, ?_⟩
    rw [Array.getElem_ofFn, evalDagU64_eq_node hwf init (by simp; exact hlt)]; simp
  · intro k hk
    have hlt : 2 * numDst + srcC + k < 2 * numDst + srcC + src2C + src3C := by omega
    refine ⟨by simp; omega, ?_⟩
    rw [Array.getElem_ofFn, evalDagU64_eq_node hwf init (by simp; exact hlt)]; simp
  · intro k hk
    have hlt : 2 * numDst + srcC + src2C + k < 2 * numDst + srcC + src2C + src3C := by omega
    refine ⟨by simp; omega, ?_⟩
    have hval : (Array.ofFn (n := src3C) fun i => 2 * numDst + srcC + src2C + i.val)[k]'(by simp; exact hk) =
        2 * numDst + srcC + src2C + k := by simp
    rw [hval, evalDagU64_eq_node hwf init (by simp [hlt])]; simp

/-! ## 2. `LayoutU64` invariants, disjointness & single/multi-source guard execution -/

theorem LayoutU64.srcRegionOk_props {dstSpan : Nat} {disp0 : Int32} {count : Nat}
    (h : LayoutU64.srcRegionOk dstSpan disp0 count = true) :
    count = 0 ∨ (2 ≤ count ∧ count ≤ 64 ∧ disp0.toInt + 8 * (count : Int) ≤ 2147483647 ∧
      dstSpan + 8 * count < 2147483648) := by
  unfold LayoutU64.srcRegionOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h0 | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact .inl h0
  · exact .inr ⟨h1, h2, by omega, h4⟩

theorem LayoutU64.ok_props {L : LayoutU64} (hok : L.ok = true) :
    rowOffsOk L.dstRows = true ∧
    0 < L.dstSpan ∧
    L.dstDisp0.toInt + L.dstSpan - 1 ≤ 2147483647 ∧
    LayoutU64.srcRegionOk L.dstSpan L.srcDisp0 L.srcCount = true ∧
    LayoutU64.srcRegionOk L.dstSpan L.src2Disp0 L.src2Count = true ∧
    LayoutU64.srcRegionOk L.dstSpan L.src3Disp0 L.src3Count = true := by
  unfold LayoutU64.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩

theorem dstRow_offset_in_span_u64 {L : LayoutU64} (hok : L.ok = true)
    {r : Nat} (hr : r < L.dstRows.size) :
    0 ≤ (L.dstRows[r]!).toInt - L.dstDisp0.toInt ∧
    ((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat + 16 ≤ L.dstSpan ∧
    L.dstDisp0.toInt + (((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat : Int) = (L.dstRows[r]!).toInt := by
  have hro := (LayoutU64.ok_props hok).1
  have hne : 0 < L.dstRows.size := by omega
  have h0 : L.dstDisp0 = L.dstRows[0]! := by
    simp [LayoutU64.dstDisp0, Array.getD, hne]
  have hmono0 : (L.dstRows[0]!).toInt ≤ (L.dstRows[r]!).toInt := by
    by_cases hrz : r = 0
    · subst hrz; omega
    · have := (rowOffsOk_mono hro (i := 0) (j := r) (by omega) hr).1; omega
  have hmono1 : (L.dstRows[r]!).toInt ≤ (L.dstRows[L.dstRows.size - 1]!).toInt := by
    by_cases hrl : r = L.dstRows.size - 1
    · subst hrl; omega
    · have := (rowOffsOk_mono hro (i := r) (j := L.dstRows.size - 1) (by omega) (by omega)).1; omega
  have hspan : L.dstSpan = ((L.dstRows[L.dstRows.size - 1]!).toInt - (L.dstRows[0]!).toInt).toNat + 16 := by
    unfold LayoutU64.dstSpan
    rw [Array.getElem?_eq_getElem hne, Array.getElem?_eq_getElem (by omega : L.dstRows.size - 1 < L.dstRows.size),
        getElem!_pos L.dstRows 0 hne, getElem!_pos L.dstRows (L.dstRows.size - 1) (by omega)]
  rw [h0, hspan]
  refine ⟨by omega, by omega, by omega⟩

/-- Byte-level disjointness between every `dst` row byte and every byte in a read-only `u64` source window. -/
def DstRegionDisjointU64 (L : LayoutU64) (dstP srcP : Word) (srcDisp0 : Int32) (srcCount : Nat) : Prop :=
  ∀ r < L.dstRows.size, ∀ b < 16, ∀ k < srcCount, ∀ j < 8,
    dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b ≠
    srcP + X86.signExtend32 srcDisp0.toUInt32 + UInt64.ofNat (8 * k + j)

theorem dstRegionDisjointU64_of_guard {L : LayoutU64} {dstP srcP : Word}
    {srcDisp0 : Int32} {srcCount : Nat}
    (hok : L.ok = true)
    (hsOk : LayoutU64.srcRegionOk L.dstSpan srcDisp0 srcCount = true)
    (hsrcPos : srcCount ≠ 0)
    (hguard : L.dstSpan + 8 * srcCount - 1 ≤
      ((dstP + X86.signExtend32 L.guardDstEndAmode.disp.toUInt32) -
       (srcP + X86.signExtend32 srcDisp0.toUInt32)).toNat) :
    DstRegionDisjointU64 L dstP srcP srcDisp0 srcCount := by
  obtain ⟨_, hdstPos, hdstEnd, _, _, _⟩ := LayoutU64.ok_props hok
  have hsProps := (LayoutU64.srcRegionOk_props hsOk).resolve_left hsrcPos
  obtain ⟨_, _, _, hsum⟩ := hsProps
  have hlo : -2147483648 ≤ L.dstDisp0.toInt + (L.dstSpan : Int) - 1 := by
    have := L.dstDisp0.le_toInt; omega
  have hdispEnd : L.guardDstEndAmode.disp.toInt = L.dstDisp0.toInt + ((L.dstSpan - 1 : Nat) : Int) := by
    unfold LayoutU64.guardDstEndAmode AddrPrefix.amode
    rw [int32_ofInt_toInt hlo hdstEnd]; omega
  have hseEnd : X86.signExtend32 L.guardDstEndAmode.disp.toUInt32 =
      X86.signExtend32 L.dstDisp0.toUInt32 + UInt64.ofNat (L.dstSpan - 1) :=
    signExtend32_add_nat_gen (by omega) hdispEnd
  have hAend : dstP + X86.signExtend32 L.guardDstEndAmode.disp.toUInt32 =
      (dstP + X86.signExtend32 L.dstDisp0.toUInt32) + UInt64.ofNat (L.dstSpan - 1) := by
    rw [hseEnd, UInt64.add_assoc]
  rw [hAend] at hguard
  have hdisj := range_disjoint_of_guard
    (A := dstP + X86.signExtend32 L.dstDisp0.toUInt32)
    (B := srcP + X86.signExtend32 srcDisp0.toUInt32)
    (lenA := L.dstSpan) (lenB := 8 * srcCount)
    hdstPos (by omega) (by omega) hguard
  intro r hr b hb k hk j hj
  obtain ⟨_, hOffIn, hOffEq⟩ := dstRow_offset_in_span_u64 hok hr
  have hseR : X86.signExtend32 (L.dstRows[r]!).toUInt32 =
      X86.signExtend32 L.dstDisp0.toUInt32 +
      UInt64.ofNat (((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat) :=
    signExtend32_add_nat_gen (by omega) hOffEq.symm
  rw [hseR, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.add_assoc]
  exact hdisj (((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat + b) (by omega) (8 * k + j) (by omega)

theorem lookupDstLaneU64_spec {L : LayoutU64} {am : Amode VReg} {r : Nat} {l : Fin 2}
    (h : L.lookupDstLane am = some (r, l)) :
    am.base = L.dst.base ∧ am.index = L.dst.index ∧ r < L.dstRows.size ∧
    am.disp.toInt = (L.dstRows[r]!).toInt + (8 * l.val : Int) := by
  unfold LayoutU64.lookupDstLane at h
  by_cases hbi : am.base != L.dst.base || am.index != L.dst.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hbi
    suffices ∀ n, n ≤ L.dstRows.size →
        LayoutU64.lookupDstLane.go L am n = some (r, l) →
        r < L.dstRows.size ∧ am.disp.toInt = (L.dstRows[r]!).toInt + (8 * l.val : Int) by
      obtain ⟨h1, h2⟩ := this L.dstRows.size (Nat.le_refl _) h
      exact ⟨hbi.1, hbi.2, h1, h2⟩
    intro n; induction n with
    | zero => intro _ hg; simp [LayoutU64.lookupDstLane.go] at hg
    | succ m ih =>
        intro hle hg
        unfold LayoutU64.lookupDstLane.go at hg
        have hlt : L.dstRows.size - (m + 1) < L.dstRows.size := by omega
        simp only [Array.getElem?_eq_getElem hlt] at hg
        split at hg
        · rename_i h0; injection hg with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rw [getElem!_pos L.dstRows _ hlt]
          have h0' : am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]'hlt).toInt = 0 := beq_iff_eq.1 h0
          exact ⟨hlt, by dsimp only; omega⟩
        · split at hg
          · rename_i h8; injection hg with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rw [getElem!_pos L.dstRows _ hlt]
            have h8' : am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]'hlt).toInt = 8 := beq_iff_eq.1 h8
            exact ⟨hlt, by dsimp only; omega⟩
          · exact ih (by omega) hg

theorem lookupDstRowU64_spec {L : LayoutU64} {am : Amode VReg} {r : Nat}
    (h : L.lookupDstRow am = some r) :
    am.base = L.dst.base ∧ am.index = L.dst.index ∧ r < L.dstRows.size ∧
    am.disp = L.dstRows[r]! := by
  unfold LayoutU64.lookupDstRow at h
  by_cases hbi : am.base != L.dst.base || am.index != L.dst.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hbi
    suffices ∀ n, n ≤ L.dstRows.size →
        LayoutU64.lookupDstRow.go L am n = some r →
        r < L.dstRows.size ∧ am.disp = L.dstRows[r]! by
      obtain ⟨h1, h2⟩ := this L.dstRows.size (Nat.le_refl _) h
      exact ⟨hbi.1, hbi.2, h1, h2⟩
    intro n; induction n with
    | zero => intro _ hg; simp [LayoutU64.lookupDstRow.go] at hg
    | succ m ih =>
        intro hle hg
        unfold LayoutU64.lookupDstRow.go at hg
        have hlt : L.dstRows.size - (m + 1) < L.dstRows.size := by omega
        simp only [Array.getElem?_eq_getElem hlt] at hg
        split at hg
        · rename_i heq; injection hg with hr; subst hr
          rw [getElem!_pos L.dstRows _ hlt]
          exact ⟨hlt, beq_iff_eq.1 heq⟩
        · exact ih (by omega) hg

theorem lookupWindowWord_spec {pfx : AddrPrefix} {disp0 : Int32} {count : Nat} {am : Amode VReg} {k : Nat}
    (h : LayoutU64.lookupWindowWord pfx disp0 count am = some k) :
    count ≠ 0 ∧ am.base = pfx.base ∧ am.index = pfx.index ∧ k < count ∧
    am.disp.toInt = disp0.toInt + (8 * k : Int) := by
  unfold LayoutU64.lookupWindowWord at h
  by_cases hbi : count == 0 || am.base != pfx.base || am.index != pfx.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Decidable.not_not] at hbi
    split at h
    · rename_i hdiv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
      split at h
      · injection h with hk; subst hk
        exact ⟨hbi.1.1, hbi.1.2, hbi.2, ‹_›, by omega⟩
      · cases h
    · cases h

theorem lookupWindowRow_spec {pfx : AddrPrefix} {disp0 : Int32} {count : Nat} {am : Amode VReg} {k : Nat}
    (h : LayoutU64.lookupWindowRow pfx disp0 count am = some k) :
    count ≠ 0 ∧ am.base = pfx.base ∧ am.index = pfx.index ∧ k + 2 ≤ count ∧
    am.disp.toInt = disp0.toInt + (8 * k : Int) := by
  unfold LayoutU64.lookupWindowRow at h
  cases hl : LayoutU64.lookupWindowWord pfx disp0 count am with
  | none => simp [hl] at h
  | some k0 =>
      simp only [hl] at h
      split at h
      · injection h with hk; subst hk
        obtain ⟨h1, h2, h3, _, h5⟩ := lookupWindowWord_spec hl
        exact ⟨h1, h2, h3, ‹_›, h5⟩
      · cases h

private theorem cmp_flags_unsignedGe_w64 (diff : Word) (span : Nat) (hspan : span < 2 ^ 64) :
    (Prod.cmp.flags .w64 diff (UInt64.ofNat span)).test .unsignedGe =
      some (decide (span ≤ diff.toNat)) := by
  have hcf : (X86.ByteEval.aluFlags .sub .w64 diff (UInt64.ofNat span)).carry =
      some (decide (diff.toNat < span)) := by
    have h : (X86.ByteEval.aluFlags .sub .w64 diff (UInt64.ofNat span)).carry =
        some (decide (diff.toNat < (UInt64.ofNat span).toNat)) := by
      simp [X86.ByteEval.aluFlags, X86.ByteEval.subFlags, X86.ByteEval.resultFlags, X86.Width.bits,
        BitVec.usubOverflow]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hspan] at h
    exact h
  simp only [Prod.flags, X86.ByteEval.Flags.test, hcf, Option.map_some, Option.some.injEq]
  by_cases h : span ≤ diff.toNat
  · simp [h, show ¬ diff.toNat < span by omega]
  · simp [h, show diff.toNat < span by omega]

private theorem test_flags_ne_zero_w64 (b : Bool) :
    (Prod.test.flags .w64 (if b then 1 else 0) (if b then 1 else 0)).test .ne = some b := by
  cases b <;> decide

/-- Combined runtime guard specification: executing `guardInstsU64` followed by `guardTermU64`
always succeeds when `dst` and every checked source prefix are defined, writes only `{t1..t5}`,
and takes the fast branch iff every checked source window satisfies the wraparound disjointness
inequality (`dstSpan + srcSpan - 1 ≤ (dstEnd - srcStart).toNat`). -/
theorem guard_exec_u64 {L : LayoutU64} {g : GuardFlags} {t1 t2 t3 t4 t5 : VReg}
    {ρ : Env} {mem : Memory} {ctx : Word} {dstP : Word}
    {evalSrc : AddrPrefix → Word}
    (hdst : evalPrefix ρ ctx L.dst = some dstP)
    (hsrcs : ∀ p d0 sp, (p, d0, sp) ∈ guardChecksU64 L g →
      evalPrefix ρ ctx p = some (evalSrc p) ∧ sp < 2 ^ 64 ∧
      t1 ∉ p.uses ∧ t2 ∉ p.uses ∧ t3 ∉ p.uses ∧ t4 ∉ p.uses ∧ t5 ∉ p.uses)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht14 : t1 ≠ t4) (ht15 : t1 ≠ t5)
    (ht25 : t2 ≠ t5) (ht35 : t3 ≠ t5) (ht45 : t4 ≠ t5)
    (hne : guardChecksU64 L g ≠ []) :
    let dstEnd := dstP + X86.signExtend32 L.guardDstEndAmode.disp.toUInt32
    let passed : Bool := (guardChecksU64 L g).all fun (p, d0, sp) =>
      decide (sp ≤ (dstEnd - (evalSrc p + X86.signExtend32 d0.toUInt32)).toNat)
    ∃ ρg, execSeq ρ mem ctx (guardInstsU64 L g t1 t2 t3 t4 t5) = some (ρg, mem) ∧
      (∀ u, u ≠ t1 → u ≠ t2 → u ≠ t3 → u ≠ t4 → u ≠ t5 → ρg[u]? = ρ[u]?) ∧
      (∀ fastL slowL,
        match guardTermU64 L g t3 t5 fastL slowL with
        | .jcc op args defs cond _ _ =>
            execJcc op args defs cond ρg mem ctx = some (ρg, mem, passed)
        | _ => False) := by
  intro dstEnd passed
  have execSub : ∀ (σ : Env) (a b : Word), σ[t1]? = some a → σ[t2]? = some b →
      Inst.exec σ mem ctx (.op (row .sub .w64 .MR) [t3] [.r t1, .r t2]) =
        some (σ.insert t3 (a - b), mem) := by
    intro σ a b h1 h2
    have h := exec_aluR .sub (w := .w64) (.inr rfl) (x := t3) (mem := mem) (ctx := ctx) h1 h2
    simpa [X86.AluOp.eval, X86.AluOp.mnemonic, row, truncate_w64] using h
  have execAnd : ∀ (σ : Env) (b1 b2 : Bool),
      σ[t5]? = some (if b1 then 1 else 0) → σ[t4]? = some (if b2 then 1 else 0) →
      Inst.exec σ mem ctx (.op (row .and .w64 .MR) [t5] [.r t5, .r t4]) =
        some (σ.insert t5 (if (b1 && b2) then 1 else 0), mem) := by
    intro σ b1 b2 h1 h2
    have h := exec_aluR .and (w := .w64) (.inr rfl) (x := t5) (mem := mem) (ctx := ctx) h1 h2
    have hand : ((if b1 then (1 : Word) else 0) &&& (if b2 then 1 else 0)) =
        if (b1 && b2) then 1 else 0 := by cases b1 <;> cases b2 <;> decide
    simpa [X86.AluOp.eval, X86.AluOp.mnemonic, row, truncate_w64, hand] using h
  have hleaDst : Inst.exec ρ mem ctx (.op leaRow [t1] [.m L.guardDstEndAmode]) =
      some (ρ.insert t1 dstEnd, mem) :=
    exec_lea (evalAmode_prefix_amode hdst L.guardDstEndAmode.disp)
  unfold guardInstsU64 guardTermU64
  cases hc : guardChecksU64 L g with
  | nil => exact absurd hc hne
  | cons c0 rest =>
      rcases c0 with ⟨p0, d0, sp0⟩
      obtain ⟨hp0, hsp0, ht1p0, ht2p0, ht3p0, ht4p0, ht5p0⟩ :=
        hsrcs p0 d0 sp0 (hc ▸ List.mem_cons_self)
      have hp0_1 : evalPrefix (ρ.insert t1 dstEnd) ctx p0 = some (evalSrc p0) := by
        rw [evalPrefix_insert_ne ht1p0]; exact hp0
      have hlea0 : Inst.exec (ρ.insert t1 dstEnd) mem ctx (.op leaRow [t2] [.m (p0.amode d0)]) =
          some ((ρ.insert t1 dstEnd).insert t2 (evalSrc p0 + X86.signExtend32 d0.toUInt32), mem) :=
        exec_lea (evalAmode_prefix_amode hp0_1 d0)
      let s0 := evalSrc p0 + X86.signExtend32 d0.toUInt32
      have hsub0 : Inst.exec ((ρ.insert t1 dstEnd).insert t2 s0) mem ctx
          (.op (row .sub .w64 .MR) [t3] [.r t1, .r t2]) =
          some (((ρ.insert t1 dstEnd).insert t2 s0).insert t3 (dstEnd - s0), mem) :=
        execSub _ dstEnd s0 (by rw [env_insert_ne (Ne.symm ht12)]; simp) (by simp)
      cases rest with
      | nil =>
          let ρg := ((ρ.insert t1 dstEnd).insert t2 s0).insert t3 (dstEnd - s0)
          refine ⟨ρg, by simp [execSeq, hleaDst, hlea0, hsub0, ρg, s0], ?_, ?_⟩
          · intro u h1 h2 h3 _ _
            simp only [ρg]
            rw [env_insert_ne (Ne.symm h3), env_insert_ne (Ne.symm h2), env_insert_ne (Ne.symm h1)]
          · intro fastL slowL
            have hfl := cmp_flags_unsignedGe_w64 (dstEnd - s0) sp0 hsp0
            have hj := execJcc_prod .cmp (w := .w64) (form := .MI) (.inr (.inr rfl))
              (ρ := ρg) (mem := mem) (ctx := ctx)
              (a₁ := .r t3) (a₂ := .i (UInt64.ofNat sp0))
              (v₁ := dstEnd - s0) (v₂ := UInt64.ofNat sp0)
              (by simp [XArg.valIn, ρg]) rfl hfl
            simpa [passed, hc, s0, row, Prod.mnemonic] using hj
      | cons c1 tail =>
          let b0 : Bool := decide (sp0 ≤ (dstEnd - s0).toNat)
          let ρ0 := (((ρ.insert t1 dstEnd).insert t2 s0).insert t3 (dstEnd - s0)).insert t5 (if b0 then 1 else 0)
          have hset0 : Inst.exec (((ρ.insert t1 dstEnd).insert t2 s0).insert t3 (dstEnd - s0)) mem ctx
              (.fused (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat sp0)] (X86.Op.setccM .unsignedGe) [t5] []) =
              some (ρ0, mem) :=
            exec_fusedSetcc Prod.cmp (w := .w64) (form := .MI) (.inr (.inr rfl))
              (a₁ := .r t3) (a₂ := .i (UInt64.ofNat sp0))
              (v₁ := dstEnd - s0) (v₂ := UInt64.ofNat sp0) (mem := mem) (ctx := ctx)
              (by simp [XArg.valIn]) rfl (cmp_flags_unsignedGe_w64 (dstEnd - s0) sp0 hsp0) t5
          have hhead : execSeq ρ mem ctx
              [ .op leaRow [t1] [.m L.guardDstEndAmode],
                .op leaRow [t2] [.m (p0.amode d0)],
                .op (row .sub .w64 .MR) [t3] [.r t1, .r t2],
                .fused (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat sp0)] (X86.Op.setccM .unsignedGe) [t5] [] ] =
              some (ρ0, mem) := by
            simp only [execSeq, hleaDst, hlea0, Option.bind_eq_bind, Option.bind_some]
            change ((Inst.exec ((ρ.insert t1 dstEnd).insert t2 s0) mem ctx _).bind _) = _
            rw [hsub0]; simp only [Option.bind_some]; rw [hset0]; rfl
          have hloop : ∀ (cs : List (AddrPrefix × Int32 × Nat)) (σ : Env) (acc : Bool),
              (∀ p d sp, (p, d, sp) ∈ cs → (p, d, sp) ∈ guardChecksU64 L g) →
              σ[t1]? = some dstEnd →
              σ[t5]? = some (if acc then 1 else 0) →
              (∀ u, u ≠ t1 → u ≠ t2 → u ≠ t3 → u ≠ t4 → u ≠ t5 → σ[u]? = ρ[u]?) →
              ∃ σ', execSeq σ mem ctx (cs.flatMap fun (p, d, sp) =>
                [ .op leaRow [t2] [.m (p.amode d)],
                  .op (row .sub .w64 .MR) [t3] [.r t1, .r t2],
                  .fused (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat sp)] (X86.Op.setccM .unsignedGe) [t4] [],
                  .op (row .and .w64 .MR) [t5] [.r t5, .r t4] ]) = some (σ', mem) ∧
                σ'[t5]? = some (if (acc && cs.all fun (p, d, sp) =>
                  decide (sp ≤ (dstEnd - (evalSrc p + X86.signExtend32 d.toUInt32)).toNat)) then 1 else 0) ∧
                (∀ u, u ≠ t1 → u ≠ t2 → u ≠ t3 → u ≠ t4 → u ≠ t5 → σ'[u]? = ρ[u]?) := by
            intro cs; induction cs with
            | nil =>
                intro σ acc _ _ h5 hpres
                exact ⟨σ, rfl, by simpa using h5, hpres⟩
            | cons ck cs' ih =>
                rcases ck with ⟨pk, dk, spk⟩
                intro σ acc hsub h1 h5 hpres
                obtain ⟨hpk, hspk, ht1pk, ht2pk, ht3pk, ht4pk, ht5pk⟩ :=
                  hsrcs pk dk spk (hsub pk dk spk List.mem_cons_self)
                have hpkσ : evalPrefix σ ctx pk = some (evalSrc pk) :=
                  (evalPrefix_congr fun r hr => hpres r (fun e => ht1pk (e ▸ hr))
                    (fun e => ht2pk (e ▸ hr)) (fun e => ht3pk (e ▸ hr))
                    (fun e => ht4pk (e ▸ hr)) (fun e => ht5pk (e ▸ hr))).trans hpk
                let sk := evalSrc pk + X86.signExtend32 dk.toUInt32
                let bk := decide (spk ≤ (dstEnd - sk).toNat)
                have hleaK : Inst.exec σ mem ctx (.op leaRow [t2] [.m (pk.amode dk)]) =
                    some (σ.insert t2 sk, mem) := exec_lea (evalAmode_prefix_amode hpkσ dk)
                have hsubK : Inst.exec (σ.insert t2 sk) mem ctx (.op (row .sub .w64 .MR) [t3] [.r t1, .r t2]) =
                    some ((σ.insert t2 sk).insert t3 (dstEnd - sk), mem) :=
                  execSub _ dstEnd sk (by rw [env_insert_ne (Ne.symm ht12)]; exact h1) (by simp)
                have hsetK : Inst.exec ((σ.insert t2 sk).insert t3 (dstEnd - sk)) mem ctx
                    (.fused (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat spk)] (X86.Op.setccM .unsignedGe) [t4] []) =
                    some (((σ.insert t2 sk).insert t3 (dstEnd - sk)).insert t4 (if bk then 1 else 0), mem) :=
                  exec_fusedSetcc Prod.cmp (w := .w64) (form := .MI) (.inr (.inr rfl))
                    (a₁ := .r t3) (a₂ := .i (UInt64.ofNat spk))
                    (v₁ := dstEnd - sk) (v₂ := UInt64.ofNat spk) (mem := mem) (ctx := ctx)
                    (by simp [XArg.valIn]) rfl (cmp_flags_unsignedGe_w64 (dstEnd - sk) spk hspk) t4
                have handK : Inst.exec (((σ.insert t2 sk).insert t3 (dstEnd - sk)).insert t4 (if bk then 1 else 0)) mem ctx
                    (.op (row .and .w64 .MR) [t5] [.r t5, .r t4]) =
                    some ((((σ.insert t2 sk).insert t3 (dstEnd - sk)).insert t4 (if bk then 1 else 0)).insert t5 (if (acc && bk) then 1 else 0), mem) :=
                  execAnd _ acc bk
                    (by rw [env_insert_ne ht45, env_insert_ne ht35, env_insert_ne ht25]; exact h5) (by simp)
                let σ1 := ((((σ.insert t2 sk).insert t3 (dstEnd - sk)).insert t4 (if bk then 1 else 0)).insert t5 (if (acc && bk) then 1 else 0))
                have hstep4 : execSeq σ mem ctx
                    [ .op leaRow [t2] [.m (pk.amode dk)],
                      .op (row .sub .w64 .MR) [t3] [.r t1, .r t2],
                      .fused (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat spk)] (X86.Op.setccM .unsignedGe) [t4] [],
                      .op (row .and .w64 .MR) [t5] [.r t5, .r t4] ] = some (σ1, mem) := by
                  simp only [execSeq, Option.bind_eq_bind]
                  rw [hleaK]; simp only [Option.bind_some]
                  rw [hsubK]; simp only [Option.bind_some]
                  rw [hsetK]; simp only [Option.bind_some]
                  rw [handK]; rfl
                have h1' : σ1[t1]? = some dstEnd := by
                  simp only [σ1]
                  rw [env_insert_ne (Ne.symm ht15), env_insert_ne (Ne.symm ht14),
                      env_insert_ne (Ne.symm ht13), env_insert_ne (Ne.symm ht12)]; exact h1
                have h5' : σ1[t5]? = some (if (acc && bk) then 1 else 0) := by simp [σ1]
                have hpres' : ∀ u, u ≠ t1 → u ≠ t2 → u ≠ t3 → u ≠ t4 → u ≠ t5 → σ1[u]? = ρ[u]? := by
                  intro u u1 u2 u3 u4 u5
                  simp only [σ1]
                  rw [env_insert_ne (Ne.symm u5), env_insert_ne (Ne.symm u4),
                      env_insert_ne (Ne.symm u3), env_insert_ne (Ne.symm u2)]
                  exact hpres u u1 u2 u3 u4 u5
                obtain ⟨σ', hexTail, h5'', hpres''⟩ := ih σ1 (acc && bk)
                  (fun p d sp hm => hsub p d sp (List.mem_cons_of_mem _ hm)) h1' h5' hpres'
                refine ⟨σ', ?_, ?_, hpres''⟩
                · rw [List.flatMap_cons, execSeq_append hstep4]; exact hexTail
                · rw [Bool.and_assoc] at h5''; exact h5''
          have hρ0_1 : ρ0[t1]? = some dstEnd := by
            simp only [ρ0]
            rw [env_insert_ne (Ne.symm ht15), env_insert_ne (Ne.symm ht13), env_insert_ne (Ne.symm ht12)]; simp
          have hρ0_5 : ρ0[t5]? = some (if b0 then 1 else 0) := by simp [ρ0]
          have hρ0_pres : ∀ u, u ≠ t1 → u ≠ t2 → u ≠ t3 → u ≠ t4 → u ≠ t5 → ρ0[u]? = ρ[u]? := by
            intro u u1 u2 u3 _ u5
            simp only [ρ0]
            rw [env_insert_ne (Ne.symm u5), env_insert_ne (Ne.symm u3),
                env_insert_ne (Ne.symm u2), env_insert_ne (Ne.symm u1)]
          obtain ⟨ρg, htailEx, hρg5, hρgPres⟩ := hloop (c1 :: tail) ρ0 b0
            (fun p d sp hm => hc ▸ List.mem_cons_of_mem _ hm) hρ0_1 hρ0_5 hρ0_pres
          refine ⟨ρg, by rw [execSeq_append hhead]; exact htailEx, hρgPres, fun fastL slowL => ?_⟩
          have hρg5' : ρg[t5]? = some (if passed then 1 else 0) := by
            have hpassEq : passed = (b0 && (c1 :: tail).all fun (p, d, sp) =>
                decide (sp ≤ (dstEnd - (evalSrc p + X86.signExtend32 d.toUInt32)).toNat)) := by
              simp [passed, hc, b0, s0]
            rwa [← hpassEq] at hρg5
          have hj := execJcc_prod .test (w := .w64) (form := .MR) (.inl rfl)
            (ρ := ρg) (mem := mem) (ctx := ctx)
            (a₁ := .r t5) (a₂ := .r t5)
            (v₁ := if passed then 1 else 0) (v₂ := if passed then 1 else 0)
            (by simp [XArg.valIn, hρg5']) (by simp [XArg.valIn, hρg5'])
            (test_flags_ne_zero_w64 passed)
          simpa [row, Prod.mnemonic] using hj

/-! ## 3. Scalar `u64` instruction inversions & `symExecScalarU64_sound` -/

theorem exec_mov64RM_load_inv {x : VReg} {am : Amode VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op mov64RM [x] [.m am]) = some (ρ', mem')) :
    ∃ addr v, evalAmode ρ ctx am = some addr ∧ mem.read? .w64 addr = .ok v ∧
      ρ' = ρ.insert x v ∧ mem' = mem := by
  have hb : bindRow mov64RM [x] [.m am] =
      some [.output (X86.Table.regSlot .w64 .write) x, .input (X86.Table.rmSlot .w64 .read) (.m am)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simpa [Bound.uses, XArg.regs] using hu⟩)
  cases hr : mem.read? .w64 addr with
  | ok v =>
      have hrun := exec_movLoad (w := .w64) (.inr rfl) (x := x) ha hr
      change Inst.exec ρ mem ctx (.op mov64RM [x] [.m am]) = some (ρ.insert x (Width.w64.truncate v), mem) at hrun
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, v, ha, hr, by rw [truncate_w64]; rfl, rfl⟩
  | error e =>
      obtain ⟨rx, m, core, hmem, hev, hrun⟩ :=
        out_in_mem (o := mov64RM) (ctx := ctx) (mem := mem) (x := x) (am := am)
          (s₁ := X86.Table.regSlot .w64 .write) (s₂ := X86.Table.rmSlot .w64 .read) rfl ha
      have hnone : Inst.exec ρ mem ctx (.op mov64RM [x] [.m am]) = none := by
        rw [hrun]; row_simp [mov64RM, hmem, hev, hr]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

theorem exec_mov64MR_store_inv {am : Amode VReg} {y : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op mov64MR [] [.m am, .r y]) = some (ρ', mem')) :
    ∃ addr vy, evalAmode ρ ctx am = some addr ∧ ρ[y]? = some vy ∧
      mem.write? .w64 addr vy = .ok mem' ∧ ρ' = ρ := by
  have hb : bindRow mov64MR [] [.m am, .r y] =
      some [.memory (X86.Table.rmSlot .w64 .write) am, .input (X86.Table.regSlot .w64 .read) (.r y)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simpa [Bound.uses] using hu⟩)
  obtain ⟨vy, hy⟩ := hdef y ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
  cases hw : mem.write? .w64 addr vy with
  | ok m' =>
      have hrun : Inst.exec ρ mem ctx (.op mov64MR [] [.m am, .r y]) = some (ρ, m') :=
        exec_storeR .w64 ha hy hw
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, vy, ha, hy, hw, rfl⟩
  | error e =>
      obtain ⟨m, arg, core, hmem, hev, hr, -, hrun⟩ :=
        mem_store (o := mov64MR) (ctx := ctx) (am := am) (b := .r y)
          (s₁ := X86.Table.rmSlot .w64 .write) (s₂ := X86.Table.regSlot .w64 .read)
          rfl ha (by simp) (fun u hu => by simp [XArg.regs] at hu; subst hu; exact ⟨vy, hy⟩)
      obtain ⟨ry, rfl, hry⟩ := hr y vy rfl hy
      have hnone : Inst.exec ρ mem ctx (.op mov64MR [] [.m am, .r y]) = none := by
        rw [hrun]; row_simp [mov64MR, hmem, hev, hry, hw]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

theorem exec_mov64MI_zero_store_inv {am : Amode VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op mov64MI [] [.m am, .i 0]) = some (ρ', mem')) :
    ∃ addr, evalAmode ρ ctx am = some addr ∧
      mem.write? .w64 addr 0 = .ok mem' ∧ ρ' = ρ := by
  have hb : bindRow mov64MI [] [.m am, .i 0] =
      some [.memory (X86.Table.rmSlot .w64 .write) am, .input (X86.Table.immSlot .imm32 .w64) (.i 0)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simpa [Bound.uses] using hu⟩)
  cases hw : mem.write? .w64 addr 0 with
  | ok m' =>
      have hrun : Inst.exec ρ mem ctx (.op mov64MI [] [.m am, .i 0]) = some (ρ, m') :=
        exec_storeI .w64 0 ha hw
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, ha, hw, rfl⟩
  | error e =>
      obtain ⟨m, arg, core, hmem, hev, -, hi, hrun⟩ :=
        mem_store (o := mov64MI) (ctx := ctx) (am := am) (b := .i 0)
          (s₁ := X86.Table.rmSlot .w64 .write) (s₂ := X86.Table.immSlot .imm32 .w64)
          rfl ha (by simp) (by simp [XArg.regs])
      have harg : arg = .imm 0 := hi 0 rfl; subst harg
      have hnone : Inst.exec ρ mem ctx (.op mov64MI [] [.m am, .i 0]) = none := by
        rw [hrun]; row_simp [mov64MI, hmem, hev, hw]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

theorem exec_mov64_reg_inv {o : X86.Op} (ho : o = mov64RM ∨ o = mov64MR)
    {x y : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op o [x] [.r y]) = some (ρ', mem')) :
    ∃ v, ρ[y]? = some v ∧ ρ' = ρ.insert x v ∧ mem' = mem := by
  rcases ho with rfl | rfl
  · have hb : bindRow mov64RM [x] [.r y] =
        some [.output (X86.Table.regSlot .w64 .write) x, .input (X86.Table.rmSlot .w64 .read) (.r y)] := rfl
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
    have hdef := execBound_uses_defined hex
    obtain ⟨v, hv⟩ := hdef y ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
    have hrun : Inst.exec ρ mem ctx (.op mov64RM [x] [.r y]) = some (ρ.insert x v, mem) := by
      obtain ⟨rx, ry, core, hmem, hry, h1⟩ :=
        out_in_reg (o := mov64RM) (ctx := ctx) (mem := mem) (x := x)
          (s₁ := X86.Table.regSlot .w64 .write) (s₂ := X86.Table.rmSlot .w64 .read) rfl hv
      rw [h1]; row_simp [mov64RM, hmem, hry, truncate_w64]
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
    rw [hex] at hrun; cases hrun
    exact ⟨v, hv, rfl, rfl⟩
  · have hb : bindRow mov64MR [x] [.r y] =
        some [.output (X86.Table.rmSlot .w64 .write) x, .input (X86.Table.regSlot .w64 .read) (.r y)] := rfl
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
    have hdef := execBound_uses_defined hex
    obtain ⟨v, hv⟩ := hdef y ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
    have hrun : Inst.exec ρ mem ctx (.op mov64MR [x] [.r y]) = some (ρ.insert x v, mem) := by
      obtain ⟨rx, ry, core, hmem, hry, h1⟩ :=
        out_in_reg (o := mov64MR) (ctx := ctx) (mem := mem) (x := x)
          (s₁ := X86.Table.rmSlot .w64 .write) (s₂ := X86.Table.regSlot .w64 .read) rfl hv
      rw [h1]; row_simp [mov64MR, hmem, hry, truncate_w64]
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
    rw [hex] at hrun; cases hrun
    exact ⟨v, hv, rfl, rfl⟩

theorem exec_movImm_zero_inv {o : X86.Op}
    (ho : o = mov64OI ∨ o = mov64MI ∨ o = mov32OI ∨ o = mov32MI)
    {x : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op o [x] [.i 0]) = some (ρ', mem')) :
    ρ' = ρ.insert x 0 ∧ mem' = mem := by
  rcases ho with rfl | rfl | rfl | rfl
  · have hrun := exec_movImm (w := .w64) (form := .OI) (.inr (.inl ⟨rfl, rfl⟩)) (ρ := ρ) (mem := mem) (ctx := ctx) x 0
    change Inst.exec ρ mem ctx (.op mov64OI [x] [.i 0]) = _ at hrun
    rw [h] at hrun; injection hrun with hp; injection hp with hρ hm; exact ⟨by simpa [truncate_w64] using hρ, hm⟩
  · have hrun := exec_movImm (w := .w64) (form := .MI) (.inr (.inr ⟨rfl, rfl⟩)) (ρ := ρ) (mem := mem) (ctx := ctx) x 0
    change Inst.exec ρ mem ctx (.op mov64MI [x] [.i 0]) = _ at hrun
    rw [h] at hrun; injection hrun with hp; injection hp with hρ hm; exact ⟨by simpa [truncate_w64] using hρ, hm⟩
  · have hrun := exec_movImm (w := .w32) (form := .OI) (.inl ⟨rfl, rfl⟩) (ρ := ρ) (mem := mem) (ctx := ctx) x 0
    change Inst.exec ρ mem ctx (.op mov32OI [x] [.i 0]) = _ at hrun
    rw [h] at hrun; injection hrun with hp; injection hp with hρ hm
    exact ⟨by simpa [show Width.w32.truncate 0 = 0 by decide] using hρ, hm⟩
  · have hb : bindRow mov32MI [x] [.i 0] =
        some [.output (X86.Table.rmSlot .w32 .write) x, .input (X86.Table.immSlot .imm32 .w32) (.i 0)] := rfl
    have hrun : Inst.exec ρ mem ctx (.op mov32MI [x] [.i 0]) = some (ρ.insert x 0, mem) := by
      obtain ⟨bR, margs, core, hmap, hass, hsl, hmem, hctx, htk, htkm, huse, hout, hrun1⟩ :=
        op_run (ρ := ρ) (mem := mem) (ctx := ctx) hb (by simp [Bound.need, Bound.fixed?, scratch, XArg.regs])
          (by simp [Bound.uses, XArg.regs]) List.nodup_nil (by simp [Bound.fixed?])
      simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output, Bound.map_fst_eq_input_i] at hmap
      obtain ⟨_, _, rfl, ⟨rx, rfl⟩, _, _, rfl, rfl, rfl⟩ := hmap
      simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hsl
      subst hsl
      rw [hrun1]; row_simp [mov32MI, hmem, X86.Table.moveImm, X86.Table.fullImm, X86.Table.ImmKind.argKind]
      rw [show Width.w32.truncate 0 = 0 by decide]
    rw [h] at hrun; injection hrun with hp; injection hp with hρ hm; exact ⟨hρ, hm⟩

theorem exec_lea_add_inv {x a b : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op leaRow [x] [.m { base := some (.r a), index := some (b, .one), disp := 0 }]) =
      some (ρ', mem')) :
    ∃ va vb, ρ[a]? = some va ∧ ρ[b]? = some vb ∧ ρ' = ρ.insert x (va + vb) ∧ mem' = mem := by
  have hb : bindRow leaRow [x] [.m { base := some (.r a), index := some (b, .one), disp := 0 }] =
      some [.output (X86.Table.regSlot .w64 .write) x,
            .input ⟨[.mem], .w64, .address, false⟩ (.m { base := some (.r a), index := some (b, .one), disp := 0 })] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨va, hva⟩ := hdef a ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self,
    by simp [Bound.uses, XArg.regs, Amode.regs]⟩
  obtain ⟨vb, hvb⟩ := hdef b ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self,
    by simp [Bound.uses, XArg.regs, Amode.regs]⟩
  have ham : Amode.evalV ρ ctx { base := some (.r a), index := some (b, .one), disp := 0 } = some (va + vb) := by
    simp [Amode.evalV, hva, hvb, X86.Scale.word,
      show X86.signExtend32 (0 : Int32).toUInt32 = 0 by decide]
  have hrun := exec_lea (x := x) (mem := mem) ham
  change Inst.exec ρ mem ctx (.op leaRow [x] [.m _]) = _ at hrun
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
  rw [hex] at hrun; cases hrun
  exact ⟨va, vb, hva, hvb, rfl, rfl⟩

private theorem toU64AluOp {mn : X86.Mnemonic} {bop : U64BinOp}
    (h : U64BinOp.ofMnemonic? mn = some bop) :
    ∃ aop : X86.AluOp, mn = aop.mnemonic ∧ ∀ x y : Word, aop.eval x y = bop.eval x y := by
  cases mn <;> simp only [U64BinOp.ofMnemonic?, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  · exact ⟨.add, rfl, fun _ _ => rfl⟩
  · exact ⟨.or,  rfl, fun _ _ => rfl⟩
  · exact ⟨.and, rfl, fun _ _ => rfl⟩
  · exact ⟨.xor, rfl, fun _ _ => rfl⟩

theorem exec_alu64_rr_inv {o : X86.Op} {bop : U64BinOp}
    (hw : o.w = .w64) (hsrc : o.src = .w64) (hform : o.form = .MR ∨ o.form = .RM)
    (hmn : U64BinOp.ofMnemonic? o.mn = some bop)
    {dst a b : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op o [dst] [.r a, .r b]) = some (ρ', mem')) :
    ∃ va vb, ρ[a]? = some va ∧ ρ[b]? = some vb ∧ ρ' = ρ.insert dst (bop.eval va vb) ∧ mem' = mem := by
  obtain ⟨aop, hmnEq, heval⟩ := toU64AluOp hmn
  rcases o with ⟨mn, w, form, src⟩
  simp only at hw hsrc hform hmnEq
  subst hw; subst hsrc; subst hmnEq
  rcases hform with rfl | rfl
  · have hb : bindRow (row aop.mnemonic .w64 .MR) [dst] [.r a, .r b] =
        some [.tied (X86.Table.rmSlot .w64 .readWrite) a dst, .input (X86.Table.regSlot .w64 .read) (.r b)] := by
      cases aop <;> rfl
    change Inst.exec ρ mem ctx (.op (row aop.mnemonic .w64 .MR) [dst] [.r a, .r b]) = _ at h
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
    have hdef := execBound_uses_defined hex
    obtain ⟨va, hva⟩ := hdef a ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
    obtain ⟨vb, hvb⟩ := hdef b ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
    have hrun := exec_aluR aop (w := .w64) (.inr rfl) (x := dst) (mem := mem) (ctx := ctx) hva hvb
    change Inst.exec ρ mem ctx (.op (row aop.mnemonic .w64 .MR) [dst] [.r a, .r b]) = _ at hrun
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
    rw [hex] at hrun; cases hrun
    exact ⟨va, vb, hva, hvb, by rw [truncate_w64, heval]; rfl, rfl⟩
  · have hb : bindRow (row aop.mnemonic .w64 .RM) [dst] [.r a, .r b] =
        some [.tied (X86.Table.regSlot .w64 .readWrite) a dst, .input (X86.Table.rmSlot .w64 .read) (.r b)] := by
      cases aop <;> rfl
    change Inst.exec ρ mem ctx (.op (row aop.mnemonic .w64 .RM) [dst] [.r a, .r b]) = _ at h
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
    have hdef := execBound_uses_defined hex
    obtain ⟨va, hva⟩ := hdef a ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
    obtain ⟨vb, hvb⟩ := hdef b ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
    have hrun : Inst.exec ρ mem ctx (.op (row aop.mnemonic .w64 .RM) [dst] [.r a, .r b]) =
        some (ρ.insert dst (Width.w64.truncate (aop.eval va vb)), mem) := by
      obtain ⟨ra, arg, core, hmem, hra, hr, -, h1⟩ :=
        tied_in (o := row aop.mnemonic .w64 .RM) (ctx := ctx) (mem := mem) (x := dst) (a := a) (b := .r b) (va := va)
          (s₁ := X86.Table.regSlot .w64 .readWrite) (s₂ := X86.Table.rmSlot .w64 .read)
          (by cases aop <;> rfl) hva (by simp) (fun y hy => by simp [XArg.regs] at hy; subst hy; exact ⟨vb, hvb⟩)
      obtain ⟨rb, rfl, hrb⟩ := hr b vb rfl hvb
      rw [h1]
      cases aop <;> row_simp [row, X86.AluOp.mnemonic, X86.AluOp.eval, hmem, hra, hrb]
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
    rw [hex] at hrun; cases hrun
    exact ⟨va, vb, hva, hvb, by rw [truncate_w64, heval]; rfl, rfl⟩

theorem exec_alu64_rm_inv {o : X86.Op} {bop : U64BinOp}
    (hw : o.w = .w64) (hsrc : o.src = .w64) (hform : o.form = .RM)
    (hmn : U64BinOp.ofMnemonic? o.mn = some bop)
    {dst a : VReg} {am : Amode VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op o [dst] [.r a, .m am]) = some (ρ', mem')) :
    ∃ va addr vb, ρ[a]? = some va ∧ evalAmode ρ ctx am = some addr ∧
      mem.read? .w64 addr = .ok vb ∧ ρ' = ρ.insert dst (bop.eval va vb) ∧ mem' = mem := by
  obtain ⟨aop, hmnEq, heval⟩ := toU64AluOp hmn
  rcases o with ⟨mn, w, form, src⟩
  simp only at hw hsrc hform hmnEq
  subst hw; subst hsrc; subst hform; subst hmnEq
  have hb : bindRow (row aop.mnemonic .w64 .RM) [dst] [.r a, .m am] =
      some [.tied (X86.Table.regSlot .w64 .readWrite) a dst, .input (X86.Table.rmSlot .w64 .read) (.m am)] := by
    cases aop <;> rfl
  change Inst.exec ρ mem ctx (.op (row aop.mnemonic .w64 .RM) [dst] [.r a, .m am]) = _ at h
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨va, hva⟩ := hdef a ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simpa [Bound.uses, XArg.regs] using hu⟩)
  cases hr : mem.read? .w64 addr with
  | ok vb =>
      have hrun := exec_aluM aop (w := .w64) (.inr rfl) (x := dst) (mem := mem) (ctx := ctx) hva ha hr
      change Inst.exec ρ mem ctx (.op (row aop.mnemonic .w64 .RM) [dst] [.r a, .m am]) = _ at hrun
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨va, addr, vb, hva, ha, hr, by rw [truncate_w64, heval]; rfl, rfl⟩
  | error e =>
      obtain ⟨ra, m, core, hmem, hra, hev, h1⟩ :=
        tied_in_mem (o := row aop.mnemonic .w64 .RM) (ctx := ctx) (mem := mem) (x := dst) (a := a) (va := va) (am := am)
          (s₁ := X86.Table.regSlot .w64 .readWrite) (s₂ := X86.Table.rmSlot .w64 .read)
          (by cases aop <;> rfl) hva ha
      have hnone : Inst.exec ρ mem ctx (.op (row aop.mnemonic .w64 .RM) [dst] [.r a, .m am]) = none := by
        rw [h1]; cases aop <;> row_simp [row, X86.AluOp.mnemonic, hra, hmem, hev, hr]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

/-! ### `ScalarInvU64` and `symExecScalarU64_sound` -/

def layoutInitU64 (L : LayoutU64) (mem₀ : Memory) (dstP srcP src2P src3P : Word) : Nat → Word :=
  fun idx =>
    let baseSrc := 2 * L.dstRows.size
    let baseSrc2 := baseSrc + L.srcCount
    let baseSrc3 := baseSrc2 + L.src2Count
    if idx < baseSrc then
      mem₀.read64 (dstP + X86.signExtend32 (L.dstRows[idx / 2]!).toUInt32 + UInt64.ofNat (8 * (idx % 2)))
    else if idx < baseSrc2 then
      mem₀.read64 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * (idx - baseSrc)))
    else if idx < baseSrc3 then
      mem₀.read64 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * (idx - baseSrc2)))
    else
      mem₀.read64 (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * (idx - baseSrc3)))

theorem SymRegsU64.get_set (regs : SymRegsU64) (r r' : VReg) (id : Nat) :
    (regs.set r id).get? r' = if r' = r then some id else regs.get? r' := by
  unfold SymRegsU64.set SymRegsU64.get?
  by_cases h : r' = r
  · subst h; simp
  · have hne : (r == r') = false := beq_false_of_ne (Ne.symm h)
    simp only [List.find?_cons, hne, h, ↓reduceIte]
    have hfilt : (regs.filter (·.1 != r)).find? (·.1 == r') = regs.find? (·.1 == r') := by
      induction regs with
      | nil => rfl
      | cons p ps ih =>
          by_cases hp : p.1 = r
          · subst hp
            have h2 : (p.1 == r') = false := beq_false_of_ne (Ne.symm h)
            simp [h2, ih]
          · have h1 : (p.1 != r) = true := bne_iff_ne.2 hp
            simp only [List.filter_cons, h1, ↓reduceIte, List.find?_cons]
            cases p.1 == r'
            · exact ih
            · rfl
    rw [hfilt]

private theorem array_get_set!_self {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]'(by simp [hi]) = v := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]

private theorem array_get_set!_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hj : j < a.size) (hne : i ≠ j) : (a.set! i v)[j]'(by simp [hj]) = a[j]'hj := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_ne (hj := hj) (h := hne)]

private theorem array_getD_set!_self {α : Type} (a : Array α) (i : Nat) (v d : α)
    (hi : i < a.size) : (a.set! i v).getD i d = v := by
  rw [Array.set!_eq_setIfInBounds]
  simp [Array.getD, hi]

private theorem array_getD_set!_ne {α : Type} (a : Array α) (i j : Nat) (v d : α)
    (hne : i ≠ j) : (a.set! i v).getD j d = a.getD j d := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < a.size
  · simp [Array.getD, hj, Array.getElem_setIfInBounds_ne (hj := hj) (h := hne)]
  · simp [Array.getD, hj]

structure ScalarInvU64 (L : LayoutU64) (dead : List VReg) (ρ₀ : Env) (mem₀ : Memory) (ctx : Word)
    (dstP srcP src2P src3P : Word) (disj1 disj2 disj3 : Prop)
    (st : SymScalarU64) (ρ : Env) (mem : Memory) : Prop where
  dagWf : DagWfU64 st.dag
  dagExt : DagExtU64 (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).1 st.dag
  dstMemSz : st.dstMem.size = L.dstRows.size
  srcNodesSz : st.srcNodes.size = L.srcCount
  src2NodesSz : st.src2Nodes.size = L.src2Count
  src3NodesSz : st.src3Nodes.size = L.src3Count
  dstReadSz : st.dstReadMask.size = L.dstRows.size
  dstWriteSz : st.dstWriteMask.size = L.dstRows.size
  srcReadSz : st.srcReadMask.size = L.srcCount
  src2ReadSz : st.src2ReadMask.size = L.src2Count
  src3ReadSz : st.src3ReadMask.size = L.src3Count
  dstPre : ∀ r ∈ L.dst.uses, ρ[r]? = ρ₀[r]?
  srcPre : L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, ρ[r]? = ρ₀[r]?
  src2Pre : L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, ρ[r]? = ρ₀[r]?
  src3Pre : L.src3Count = 0 ∨ ∀ r ∈ L.src3.uses, ρ[r]? = ρ₀[r]?
  envDead : ∀ r, r ∉ dead → ρ[r]? = ρ₀[r]?
  perms : mem.readable = mem₀.readable ∧ mem.writable = mem₀.writable
  srcNodesVal : ∀ k (hk : k < L.srcCount),
    st.srcNodes[k]'(by omega) < st.dag.size ∧
    evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.srcNodes[k]'(by omega)) =
      mem₀.read64 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k))
  src2NodesVal : ∀ k (hk : k < L.src2Count),
    st.src2Nodes[k]'(by omega) < st.dag.size ∧
    evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src2Nodes[k]'(by omega)) =
      mem₀.read64 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k))
  src3NodesVal : ∀ k (hk : k < L.src3Count),
    st.src3Nodes[k]'(by omega) < st.dag.size ∧
    evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src3Nodes[k]'(by omega)) =
      mem₀.read64 (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k))
  regsVal : ∀ r id, st.regs.get? r = some id →
    id < st.dag.size ∧ ρ[r]? = some (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) id)
  dstMemVal : ∀ r (hr : r < L.dstRows.size) (l : Fin 2),
    (st.dstMem[r]'(by omega)).get l < st.dag.size ∧
    mem.read64 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * l.val)) =
      evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) ((st.dstMem[r]'(by omega)).get l)
  memOutside : ∀ p,
    (∀ r < L.dstRows.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
    mem.bytes p = mem₀.bytes p
  memUnwritten : st.seenDstWrite = false → mem = mem₀
  dstReadPerm : ∀ r (hr : r < L.dstRows.size) (l : Fin 2),
    (st.dstReadMask[r]'(by omega)).get l = true →
    Memory.rangeAllowed mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * l.val)) 8 = true
  dstWritePerm : ∀ r (hr : r < L.dstRows.size) (l : Fin 2),
    (st.dstWriteMask[r]'(by omega)).get l = true →
    Memory.rangeAllowed mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * l.val)) 8 = true
  srcReadPerm : ∀ k (hk : k < L.srcCount),
    st.srcReadMask[k]'(by omega) = true →
    Memory.rangeAllowed mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true
  src2ReadPerm : ∀ k (hk : k < L.src2Count),
    st.src2ReadMask[k]'(by omega) = true →
    Memory.rangeAllowed mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true
  src3ReadPerm : ∀ k (hk : k < L.src3Count),
    st.src3ReadMask[k]'(by omega) = true →
    Memory.rangeAllowed mem₀.readable (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true

private theorem scalarInv_extend_dag {L : LayoutU64} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P src3P : Word} {disj1 disj2 disj3 : Prop}
    {st : SymScalarU64} {ρ : Env} {mem : Memory} {dag' : LaneDagU64}
    (hinv : ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3 st ρ mem)
    (hwf' : DagWfU64 dag') (hext : DagExtU64 st.dag dag') :
    ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3 { st with dag := dag' } ρ mem :=
  { hinv with
    dagWf := hwf'
    dagExt := hinv.dagExt.trans hext
    srcNodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.srcNodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    src2NodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.src2NodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    src3NodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.src3NodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    regsVal := fun r id hg =>
      let ⟨hlt, hev⟩ := hinv.regsVal r id hg
      ⟨Nat.lt_of_lt_of_le hlt hext.le, by rw [evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt]; exact hev⟩
    dstMemVal := fun r hr l =>
      let ⟨hlt, hev⟩ := hinv.dstMemVal r hr l
      ⟨Nat.lt_of_lt_of_le hlt hext.le, by rw [evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt]; exact hev⟩ }

private theorem scalarInv_set_reg {L : LayoutU64} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P src3P : Word} {disj1 disj2 disj3 : Prop}
    {st : SymScalarU64} {ρ : Env} {mem : Memory}
    (hinv : ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3 st ρ mem)
    (dst : VReg) (nid : Nat) (hlt : nid < st.dag.size)
    (hdead : dst ∈ dead)
    (hdstSafe : ∀ r ∈ L.dst.uses, r ≠ dst)
    (hsrcSafe : L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, r ≠ dst)
    (hsrc2Safe : L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, r ≠ dst)
    (hsrc3Safe : L.src3Count = 0 ∨ ∀ r ∈ L.src3.uses, r ≠ dst) :
    ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3
      { st with regs := st.regs.set dst nid }
      (ρ.insert dst (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) nid)) mem :=
  { hinv with
    dstPre := fun r hr => by rw [env_insert_ne (Ne.symm (hdstSafe r hr))]; exact hinv.dstPre r hr
    srcPre := by
      rcases hinv.srcPre with h0 | hp
      · exact .inl h0
      · rcases hsrcSafe with h0 | hs
        · exact .inl h0
        · exact .inr fun r hr => by rw [env_insert_ne (Ne.symm (hs r hr))]; exact hp r hr
    src2Pre := by
      rcases hinv.src2Pre with h0 | hp
      · exact .inl h0
      · rcases hsrc2Safe with h0 | hs
        · exact .inl h0
        · exact .inr fun r hr => by rw [env_insert_ne (Ne.symm (hs r hr))]; exact hp r hr
    src3Pre := by
      rcases hinv.src3Pre with h0 | hp
      · exact .inl h0
      · rcases hsrc3Safe with h0 | hs
        · exact .inl h0
        · exact .inr fun r hr => by rw [env_insert_ne (Ne.symm (hs r hr))]; exact hp r hr
    envDead := fun r hr => by
      have hne : dst ≠ r := fun e => hr (e ▸ hdead)
      rw [env_insert_ne hne]; exact hinv.envDead r hr
    regsVal := fun r id hg => by
      rw [SymRegsU64.get_set] at hg
      by_cases hrd : r = dst
      · subst hrd; simp only [↓reduceIte, Option.some.injEq] at hg; subst hg; exact ⟨hlt, by simp⟩
      · simp only [hrd, ↓reduceIte] at hg
        rw [env_insert_ne (Ne.symm hrd)]; exact hinv.regsVal r id hg }

/-! ### Monotonicity of scalar symbolic flags & `symReadMem64_sound` -/

private structure ScalarMonoU64 (st st' : SymScalarU64) : Prop where
  seenW : st.seenDstWrite = true → st'.seenDstWrite = true
  srcAfter : st.srcReadAfterDstWrite = true → st'.srcReadAfterDstWrite = true
  src2After : st.src2ReadAfterDstWrite = true → st'.src2ReadAfterDstWrite = true
  src3After : st.src3ReadAfterDstWrite = true → st'.src3ReadAfterDstWrite = true

private theorem ScalarMonoU64.refl (st : SymScalarU64) : ScalarMonoU64 st st :=
  ⟨id, id, id, id⟩

private theorem ScalarMonoU64.trans {a b c : SymScalarU64}
    (h1 : ScalarMonoU64 a b) (h2 : ScalarMonoU64 b c) : ScalarMonoU64 a c :=
  ⟨h2.seenW ∘ h1.seenW, h2.srcAfter ∘ h1.srcAfter, h2.src2After ∘ h1.src2After, h2.src3After ∘ h1.src3After⟩

private theorem amode_eq_prefix_amode {am : Amode VReg} {p : AddrPrefix}
    (hb : am.base = p.base) (hi : am.index = p.index) : am = p.amode am.disp := by
  cases am; cases p; simp_all [AddrPrefix.amode]

private theorem symReadMem64_mono {L : LayoutU64} {st st' : SymScalarU64} {am : Amode VReg} {nid : Nat}
    (h : symReadMem64 L st am = some (nid, st')) : ScalarMonoU64 st st' := by
  unfold symReadMem64 at h
  cases h1 : L.lookupDstLane am with
  | some p =>
      rw [h1] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      exact ⟨fun ha => ha, fun ha => ha, fun ha => ha, fun ha => ha⟩
  | none =>
      rw [h1] at h
      cases h2 : L.lookupSrcWord am with
      | some k =>
          rw [h2] at h
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h
          exact ⟨fun ha => ha, fun ha => by simp [ha], fun ha => ha, fun ha => ha⟩
      | none =>
          rw [h2] at h
          cases h3 : L.lookupSrc2Word am with
          | some k =>
              rw [h3] at h
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, _, rfl⟩ := h
              exact ⟨fun ha => ha, fun ha => ha, fun ha => by simp [ha], fun ha => ha⟩
          | none =>
              rw [h3] at h
              cases h4 : L.lookupSrc3Word am with
              | some k =>
                  rw [h4] at h
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, _, _, rfl⟩ := h
                  exact ⟨fun ha => ha, fun ha => ha, fun ha => ha, fun ha => by simp [ha]⟩
              | none => rw [h4] at h; cases h

private theorem symStepScalarU64_mono {L : LayoutU64} {st st' : SymScalarU64} {inst : Inst VReg}
    (h : symStepScalarU64 L st inst = some st') : ScalarMonoU64 st st' := by
  unfold symStepScalarU64 at h
  split at h
  · injection h with hs; subst hs; exact ⟨fun ha => ha, fun ha => ha, fun ha => ha, fun ha => ha⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; exact ⟨fun ha => ha, fun ha => ha, fun ha => ha, fun ha => ha⟩
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; exact ⟨fun ha => ha, fun ha => ha, fun ha => ha, fun ha => ha⟩
    · cases h
  · split at h
    · injection h with hs; subst hs; exact ⟨fun ha => ha, fun ha => ha, fun ha => ha, fun ha => ha⟩
    · cases h
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨nid, st1⟩, hrm, rfl⟩ := h
      have m := symReadMem64_mono hrm
      exact ⟨m.seenW, m.srcAfter, m.src2After, m.src3After⟩
    · split at h
      · split at h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨fun ha => ha, fun ha => ha, fun ha => ha, fun ha => ha⟩
        · cases h
      · cases h
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨r, l⟩, _, _, _, rfl⟩ := h
      exact ⟨fun _ => rfl, fun ha => ha, fun ha => ha, fun ha => ha⟩
    · cases h
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨r, l⟩, _, rfl⟩ := h
      exact ⟨fun _ => rfl, fun ha => ha, fun ha => ha, fun ha => ha⟩
    · cases h
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨fun ha => ha, fun ha => ha, fun ha => ha, fun ha => ha⟩
    · cases h
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, _, ⟨nid, st1⟩, hrm, rfl⟩ := h
      have m := symReadMem64_mono hrm
      exact ⟨m.seenW, m.srcAfter, m.src2After, m.src3After⟩
    · cases h
  · cases h

private theorem foldlM_scalar_mono {L : LayoutU64} {is : List (Inst VReg)} {st st' : SymScalarU64}
    (h : is.foldlM (symStepScalarU64 L) st = some st') : ScalarMonoU64 st st' := by
  induction is generalizing st with
  | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h; exact ScalarMonoU64.refl st
  | cons i rest ih =>
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨st1, hs, hr⟩ := h
      exact (symStepScalarU64_mono hs).trans (ih hr)

private theorem read64_of_mem_eq_mem0 {L : LayoutU64} {mem mem₀ : Memory} {dstP srcP : Word}
    {srcDisp0 : Int32} {srcCount k : Nat}
    (hk : k < srcCount)
    (hdisj : DstRegionDisjointU64 L dstP srcP srcDisp0 srcCount)
    (hout : ∀ p, (∀ r < L.dstRows.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
      mem.bytes p = mem₀.bytes p) :
    mem.read64 (srcP + X86.signExtend32 srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) =
      mem₀.read64 (srcP + X86.signExtend32 srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) := by
  simp only [Memory.read64, Memory.read, Width.bytes]
  apply readLittle_congr; intro j hj
  apply hout; intro r hr b hb heq
  rw [UInt64.add_assoc, ← UInt64.ofNat_add] at heq
  exact hdisj r hr b hb k hk j hj heq.symm

private theorem setRow2Mem_size (arr : Array (Row2 Nat)) (r : Nat) (l : Fin 2) (v : Nat) :
    (setRow2Mem arr r l v).size = arr.size := by
  unfold setRow2Mem; cases arr[r]? <;> simp

private theorem array_getElem_congr {α : Type} {a b : Array α} (h : a = b) (i : Nat)
    (h1 : i < a.size) (h2 : i < b.size) : a[i]'h1 = b[i]'h2 := by
  subst h; rfl

private theorem setRow2Mem_get (arr : Array (Row2 Nat)) (r r' : Nat) (l : Fin 2) (v : Nat)
    (hr' : r' < arr.size) :
    (setRow2Mem arr r l v)[r']'(by rw [setRow2Mem_size]; exact hr') =
      if r = r' then (arr[r']'hr').set l v else arr[r']'hr' := by
  by_cases hr : r < arr.size
  · have heq : setRow2Mem arr r l v = arr.set! r ((arr[r]'hr).set l v) := by
      unfold setRow2Mem; rw [Array.getElem?_eq_getElem hr]
    rw [array_getElem_congr heq r' _ (by simp [hr'])]
    by_cases hrr : r = r'
    · subst hrr; simp only [↓reduceIte]; exact array_get_set!_self _ _ _ hr'
    · simp only [hrr, ↓reduceIte]; exact array_get_set!_ne _ _ _ _ hr' hrr
  · have heq : setRow2Mem arr r l v = arr := by
      unfold setRow2Mem; rw [Array.getElem?_eq_none (by omega)]
    rw [array_getElem_congr heq r' _ hr']
    have hne : r ≠ r' := by omega
    simp [hne]

private theorem markMask2_size (arr : Array (Row2 Bool)) (r : Nat) (l : Fin 2) :
    (markMask2 arr r l).size = arr.size := by
  unfold markMask2; cases arr[r]? <;> simp

private theorem markMask2_get (arr : Array (Row2 Bool)) (r r' : Nat) (l : Fin 2)
    (hr' : r' < arr.size) :
    (markMask2 arr r l)[r']'(by rw [markMask2_size]; exact hr') =
      if r = r' then (arr[r']'hr').set l true else arr[r']'hr' := by
  by_cases hr : r < arr.size
  · have heq : markMask2 arr r l = arr.set! r ((arr[r]'hr).set l true) := by
      unfold markMask2; rw [Array.getElem?_eq_getElem hr]
    rw [array_getElem_congr heq r' _ (by simp [hr'])]
    by_cases hrr : r = r'
    · subst hrr; simp only [↓reduceIte]; exact array_get_set!_self _ _ _ hr'
    · simp only [hrr, ↓reduceIte]; exact array_get_set!_ne _ _ _ _ hr' hrr
  · have heq : markMask2 arr r l = arr := by
      unfold markMask2; rw [Array.getElem?_eq_none (by omega)]
    rw [array_getElem_congr heq r' _ hr']
    have hne : r ≠ r' := by omega
    simp [hne]

private theorem symReadMem64_sound {L : LayoutU64} {dead : List VReg} {ρ₀ ρ : Env}
    {mem₀ mem : Memory} {ctx dstP srcP src2P src3P : Word}
    {disj1 disj2 disj3 : Prop}
    {st st' : SymScalarU64} {am : Amode VReg} {id : Nat} {addr v : Word}
    (hok : L.ok = true)
    (hdstP : evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hsrc3P : L.src3Count = 0 ∨ evalPrefix ρ₀ ctx L.src3 = some src3P)
    (hdisj1 : st'.srcReadAfterDstWrite = true → DstRegionDisjointU64 L dstP srcP L.srcDisp0 L.srcCount)
    (hdisj2 : st'.src2ReadAfterDstWrite = true → DstRegionDisjointU64 L dstP src2P L.src2Disp0 L.src2Count)
    (hdisj3 : st'.src3ReadAfterDstWrite = true → DstRegionDisjointU64 L dstP src3P L.src3Disp0 L.src3Count)
    (hinv : ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3 st ρ mem)
    (hrm : symReadMem64 L st am = some (id, st'))
    (ha : evalAmode ρ ctx am = some addr)
    (hr : mem.read? .w64 addr = .ok v) :
    id < st'.dag.size ∧
    v = evalDagU64 st'.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) id ∧
    ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3 st' ρ mem := by
  obtain ⟨hro, _, _, hs1Ok, hs2Ok, hs3Ok⟩ := LayoutU64.ok_props hok
  obtain ⟨hpermR, hv⟩ := read_w64_iff.1 hr
  rw [hinv.perms.1] at hpermR
  have hdstMSz := hinv.dstMemSz; have hdstRSz := hinv.dstReadSz
  have hsrcNSz := hinv.srcNodesSz; have hsrcRSz := hinv.srcReadSz
  have hsrc2NSz := hinv.src2NodesSz; have hsrc2RSz := hinv.src2ReadSz
  have hsrc3NSz := hinv.src3NodesSz; have hsrc3RSz := hinv.src3ReadSz
  unfold symReadMem64 at hrm
  cases hld : L.lookupDstLane am with
  | some rl =>
      rcases rl with ⟨r, lane⟩
      rw [hld] at hrm
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
      obtain ⟨id0, hget, rfl, rfl⟩ := hrm
      obtain ⟨hamb, hami, hrlt, hdisp⟩ := lookupDstLaneU64_spec hld
      have hdstρ : evalPrefix ρ ctx L.dst = some dstP :=
        (evalPrefix_congr fun u hu => hinv.dstPre u hu).trans hdstP
      have hse : X86.signExtend32 am.disp.toUInt32 =
          X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * lane.val) :=
        signExtend32_add_nat_gen (by have := lane.isLt; omega) hdisp
      have haddr : addr = dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * lane.val) := by
        have h1 : evalAmode ρ ctx am = some (dstP + X86.signExtend32 am.disp.toUInt32) := by
          rw [amode_eq_prefix_amode hamb hami]; exact evalAmode_prefix_amode hdstρ am.disp
        rw [ha] at h1; injection h1 with h1; rw [h1, hse, UInt64.add_assoc]
      have hgetEq : id0 = (st.dstMem[r]'(by omega)).get lane := by
        unfold getRow2Mem? at hget
        rw [Array.getElem?_eq_getElem (by omega : r < st.dstMem.size)] at hget
        injection hget with hget; exact hget.symm
      subst hgetEq
      obtain ⟨hltId, hval⟩ := hinv.dstMemVal r hrlt lane
      refine ⟨hltId, by rw [hv, haddr, hval], { hinv with
        dstReadSz := by rw [markMask2_size, hinv.dstReadSz]
        dstReadPerm := fun r' hr' l' hm => by
          rw [markMask2_get st.dstReadMask r r' lane (by omega)] at hm
          by_cases hrr : r = r'
          · subst hrr
            simp only [↓reduceIte, Row2.get_set] at hm
            by_cases hll : l' = lane
            · subst hll; rwa [← haddr]
            · simp only [hll, ↓reduceIte] at hm
              exact hinv.dstReadPerm r hr' l' hm
          · simp only [hrr, ↓reduceIte] at hm
            exact hinv.dstReadPerm r' hr' l' hm }⟩
  | none =>
      rw [hld] at hrm
      cases hls1 : L.lookupSrcWord am with
      | some k =>
          rw [hls1] at hrm
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
          obtain ⟨id0, hget, rfl, rfl⟩ := hrm
          obtain ⟨hcnt, hamb, hami, hklt, hdisp⟩ := lookupWindowWord_spec hls1
          have hsrcρ : evalPrefix ρ ctx L.src = some srcP :=
            (evalPrefix_congr fun u hu => (hinv.srcPre.resolve_left hcnt) u hu).trans (hsrcP.resolve_left hcnt)
          have hsrcProps := (LayoutU64.srcRegionOk_props hs1Ok).resolve_left hcnt
          have hse : X86.signExtend32 am.disp.toUInt32 =
              X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k) :=
            signExtend32_add_nat_gen (by omega) hdisp
          have haddr : addr = srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k) := by
            have h1 : evalAmode ρ ctx am = some (srcP + X86.signExtend32 am.disp.toUInt32) := by
              rw [amode_eq_prefix_amode hamb hami]; exact evalAmode_prefix_amode hsrcρ am.disp
            rw [ha] at h1; injection h1 with h1; rw [h1, hse, UInt64.add_assoc]
          have hgetEq : id0 = st.srcNodes[k]'(by omega) := by
            rw [Array.getElem?_eq_getElem (by omega : k < st.srcNodes.size)] at hget
            injection hget with hget; exact hget.symm
          subst hgetEq
          obtain ⟨hltId, hval⟩ := hinv.srcNodesVal k hklt
          have hreadEq : mem.read64 addr = mem₀.read64 addr := by
            cases hsw : st.seenDstWrite with
            | false => rw [hinv.memUnwritten hsw]
            | true =>
                rw [haddr]
                exact read64_of_mem_eq_mem0 hklt (hdisj1 (by simp [hsw])) hinv.memOutside
          refine ⟨hltId, by rw [hv, hreadEq, haddr, hval], { hinv with
            srcReadSz := by simp [hinv.srcReadSz]
            srcReadPerm := fun k' hk' hm => by
              by_cases hkk : k = k'
              · subst hkk; rwa [← haddr]
              · rw [array_get_set!_ne _ _ _ _ (by omega) hkk] at hm
                exact hinv.srcReadPerm k' hk' hm }⟩
      | none =>
          rw [hls1] at hrm
          cases hls2 : L.lookupSrc2Word am with
          | some k =>
              rw [hls2] at hrm
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
              obtain ⟨id0, hget, rfl, rfl⟩ := hrm
              obtain ⟨hcnt, hamb, hami, hklt, hdisp⟩ := lookupWindowWord_spec hls2
              have hsrc2ρ : evalPrefix ρ ctx L.src2 = some src2P :=
                (evalPrefix_congr fun u hu => (hinv.src2Pre.resolve_left hcnt) u hu).trans (hsrc2P.resolve_left hcnt)
              have hsrc2Props := (LayoutU64.srcRegionOk_props hs2Ok).resolve_left hcnt
              have hse : X86.signExtend32 am.disp.toUInt32 =
                  X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k) :=
                signExtend32_add_nat_gen (by omega) hdisp
              have haddr : addr = src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k) := by
                have h1 : evalAmode ρ ctx am = some (src2P + X86.signExtend32 am.disp.toUInt32) := by
                  rw [amode_eq_prefix_amode hamb hami]; exact evalAmode_prefix_amode hsrc2ρ am.disp
                rw [ha] at h1; injection h1 with h1; rw [h1, hse, UInt64.add_assoc]
              have hgetEq : id0 = st.src2Nodes[k]'(by omega) := by
                rw [Array.getElem?_eq_getElem (by omega : k < st.src2Nodes.size)] at hget
                injection hget with hget; exact hget.symm
              subst hgetEq
              obtain ⟨hltId, hval⟩ := hinv.src2NodesVal k hklt
              have hreadEq : mem.read64 addr = mem₀.read64 addr := by
                cases hsw : st.seenDstWrite with
                | false => rw [hinv.memUnwritten hsw]
                | true =>
                    rw [haddr]
                    exact read64_of_mem_eq_mem0 hklt (hdisj2 (by simp [hsw])) hinv.memOutside
              refine ⟨hltId, by rw [hv, hreadEq, haddr, hval], { hinv with
                src2ReadSz := by simp [hinv.src2ReadSz]
                src2ReadPerm := fun k' hk' hm => by
                  by_cases hkk : k = k'
                  · subst hkk; rwa [← haddr]
                  · rw [array_get_set!_ne _ _ _ _ (by omega) hkk] at hm
                    exact hinv.src2ReadPerm k' hk' hm }⟩
          | none =>
              rw [hls2] at hrm
              cases hls3 : L.lookupSrc3Word am with
              | some k =>
                  rw [hls3] at hrm
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                  obtain ⟨id0, hget, rfl, rfl⟩ := hrm
                  obtain ⟨hcnt, hamb, hami, hklt, hdisp⟩ := lookupWindowWord_spec hls3
                  have hsrc3ρ : evalPrefix ρ ctx L.src3 = some src3P :=
                    (evalPrefix_congr fun u hu => (hinv.src3Pre.resolve_left hcnt) u hu).trans (hsrc3P.resolve_left hcnt)
                  have hsrc3Props := (LayoutU64.srcRegionOk_props hs3Ok).resolve_left hcnt
                  have hse : X86.signExtend32 am.disp.toUInt32 =
                      X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k) :=
                    signExtend32_add_nat_gen (by omega) hdisp
                  have haddr : addr = src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k) := by
                    have h1 : evalAmode ρ ctx am = some (src3P + X86.signExtend32 am.disp.toUInt32) := by
                      rw [amode_eq_prefix_amode hamb hami]; exact evalAmode_prefix_amode hsrc3ρ am.disp
                    rw [ha] at h1; injection h1 with h1; rw [h1, hse, UInt64.add_assoc]
                  have hgetEq : id0 = st.src3Nodes[k]'(by omega) := by
                    rw [Array.getElem?_eq_getElem (by omega : k < st.src3Nodes.size)] at hget
                    injection hget with hget; exact hget.symm
                  subst hgetEq
                  obtain ⟨hltId, hval⟩ := hinv.src3NodesVal k hklt
                  have hreadEq : mem.read64 addr = mem₀.read64 addr := by
                    cases hsw : st.seenDstWrite with
                    | false => rw [hinv.memUnwritten hsw]
                    | true =>
                        rw [haddr]
                        exact read64_of_mem_eq_mem0 hklt (hdisj3 (by simp [hsw])) hinv.memOutside
                  refine ⟨hltId, by rw [hv, hreadEq, haddr, hval], { hinv with
                    src3ReadSz := by simp [hinv.src3ReadSz]
                    src3ReadPerm := fun k' hk' hm => by
                      by_cases hkk : k = k'
                      · subst hkk; rwa [← haddr]
                      · rw [array_get_set!_ne _ _ _ _ (by omega) hkk] at hm
                        exact hinv.src3ReadPerm k' hk' hm }⟩
              | none => rw [hls3] at hrm; cases hrm

private theorem scalarInv_write_dst {L : LayoutU64} {dead : List VReg} {ρ₀ ρ : Env}
    {mem₀ mem : Memory} {ctx dstP srcP src2P src3P : Word}
    {disj1 disj2 disj3 : Prop}
    {st : SymScalarU64} {am : Amode VReg} {r : Nat} {lane : Fin 2} {id : Nat} {addr : Word}
    (hok : L.ok = true)
    (hdstP : evalPrefix ρ₀ ctx L.dst = some dstP)
    (hinv : ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3 st ρ mem)
    (hld : L.lookupDstLane am = some (r, lane))
    (ha : evalAmode ρ ctx am = some addr)
    (hpermW : Memory.rangeAllowed mem.writable addr 8 = true)
    (hidLt : id < st.dag.size) :
    ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3
      { st with
        dstMem := setRow2Mem st.dstMem r lane id
        dstWriteMask := markMask2 st.dstWriteMask r lane
        seenDstWrite := true }
      ρ (mem.write64 addr (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) id)) := by
  obtain ⟨hro, _, _, _, _, _⟩ := LayoutU64.ok_props hok
  obtain ⟨hamb, hami, hrlt, hdisp⟩ := lookupDstLaneU64_spec hld
  have hdstMSz := hinv.dstMemSz; have hdstWSz := hinv.dstWriteSz
  have hdstρ : evalPrefix ρ ctx L.dst = some dstP :=
    (evalPrefix_congr fun u hu => hinv.dstPre u hu).trans hdstP
  have hse : X86.signExtend32 am.disp.toUInt32 =
      X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * lane.val) :=
    signExtend32_add_nat_gen (by have := lane.isLt; omega) hdisp
  have haddr : addr = dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * lane.val) := by
    have h1 : evalAmode ρ ctx am = some (dstP + X86.signExtend32 am.disp.toUInt32) := by
      rw [amode_eq_prefix_amode hamb hami]; exact evalAmode_prefix_amode hdstρ am.disp
    rw [ha] at h1; injection h1 with h1; rw [h1, hse, UInt64.add_assoc]
  rw [hinv.perms.2] at hpermW
  refine { hinv with
    dstMemSz := by rw [setRow2Mem_size, hinv.dstMemSz]
    dstWriteSz := by rw [markMask2_size, hinv.dstWriteSz]
    perms := ⟨by simp only [Memory.write64, Memory.write]; rw [X86.MemWord.writeLittle_readable]; exact hinv.perms.1,
              by simp only [Memory.write64, Memory.write]; rw [X86.MemWord.writeLittle_writable]; exact hinv.perms.2⟩
    dstMemVal := fun r' hr' l' => by
      rw [setRow2Mem_get st.dstMem r r' lane id (by omega)]
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte, Row2.get_set]
        by_cases hll : l' = lane
        · subst hll
          simp only [↓reduceIte]
          exact ⟨hidLt, by rw [← haddr, read64_write64_self]⟩
        · simp only [hll, ↓reduceIte]
          obtain ⟨hlt0, hv0⟩ := hinv.dstMemVal r hr' l'
          refine ⟨hlt0, ?_⟩
          rw [haddr, read64_write64_disjoint _ _ _ _ (lane64_disjoint_same_row _ hll)]
          exact hv0
      · simp only [hrr, ↓reduceIte]
        obtain ⟨hlt0, hv0⟩ := hinv.dstMemVal r' hr' l'
        refine ⟨hlt0, ?_⟩
        rw [haddr, read64_write64_disjoint]
        · exact hv0
        · intro i hi j hj heq
          rw [UInt64.add_assoc _ (UInt64.ofNat (8 * l'.val)), ← UInt64.ofNat_add,
              UInt64.add_assoc _ (UInt64.ofNat (8 * lane.val)), ← UInt64.ofNat_add] at heq
          exact rowOffsOk_disjoint hro dstP hr' hrlt (Ne.symm hrr) (by have := l'.isLt; omega)
            (by have := lane.isLt; omega) heq
    memOutside := fun p hp => by
      have hne : ∀ j < 8, p ≠ addr + UInt64.ofNat j := by
        intro j hj heq
        rw [haddr, UInt64.add_assoc, ← UInt64.ofNat_add] at heq
        exact hp r hrlt (8 * lane.val + j) (by have := lane.isLt; omega) heq
      have hwb : (mem.write64 addr (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) id)).bytes p =
          mem.bytes p := writeLittle_bytes_other mem addr _ 8 hne
      rw [hwb]; exact hinv.memOutside p hp
    memUnwritten := fun h => by cases h
    dstWritePerm := fun r' hr' l' hm => by
      rw [markMask2_get st.dstWriteMask r r' lane (by omega)] at hm
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte, Row2.get_set] at hm
        by_cases hll : l' = lane
        · subst hll; rwa [← haddr]
        · simp only [hll, ↓reduceIte] at hm
          exact hinv.dstWritePerm r hr' l' hm
      · simp only [hrr, ↓reduceIte] at hm
        exact hinv.dstWritePerm r' hr' l' hm }

theorem symStepScalarU64_sound {L : LayoutU64} {dead : List VReg} {ρ₀ ρ ρ' : Env}
    {mem₀ mem mem' : Memory} {ctx dstP srcP src2P src3P : Word}
    {disj1 disj2 disj3 : Prop}
    {st st' : SymScalarU64} {inst : Inst VReg}
    (hok : L.ok = true)
    (hdstP : evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hsrc3P : L.src3Count = 0 ∨ evalPrefix ρ₀ ctx L.src3 = some src3P)
    (hdisj1 : st'.srcReadAfterDstWrite = true → DstRegionDisjointU64 L dstP srcP L.srcDisp0 L.srcCount)
    (hdisj2 : st'.src2ReadAfterDstWrite = true → DstRegionDisjointU64 L dstP src2P L.src2Disp0 L.src2Count)
    (hdisj3 : st'.src3ReadAfterDstWrite = true → DstRegionDisjointU64 L dstP src3P L.src3Disp0 L.src3Count)
    (hdead : ∀ d ∈ inst.defs, d ∈ dead)
    (hdstSafe : ∀ r ∈ L.dst.uses, ∀ d ∈ inst.defs, r ≠ d)
    (hsrcSafe : L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, ∀ d ∈ inst.defs, r ≠ d)
    (hsrc2Safe : L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, ∀ d ∈ inst.defs, r ≠ d)
    (hsrc3Safe : L.src3Count = 0 ∨ ∀ r ∈ L.src3.uses, ∀ d ∈ inst.defs, r ≠ d)
    (hinv : ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3 st ρ mem)
    (hsym : symStepScalarU64 L st inst = some st')
    (hexec : Inst.exec ρ mem ctx inst = some (ρ', mem')) :
    ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P disj1 disj2 disj3 st' ρ' mem' := by
  have mkSafe : ∀ (d : VReg), d ∈ inst.defs →
      d ∈ dead ∧ (∀ r ∈ L.dst.uses, r ≠ d) ∧
      (L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, r ≠ d) ∧
      (L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, r ≠ d) ∧
      (L.src3Count = 0 ∨ ∀ r ∈ L.src3.uses, r ≠ d) := fun d hd =>
    ⟨hdead d hd, fun r hr => hdstSafe r hr d hd,
     hsrcSafe.elim .inl (fun h => .inr fun r hr => h r hr d hd),
     hsrc2Safe.elim .inl (fun h => .inr fun r hr => h r hr d hd),
     hsrc3Safe.elim .inl (fun h => .inr fun r hr => h r hr d hd)⟩
  unfold symStepScalarU64 at hsym
  split at hsym
  · rename_i dst
    injection hsym with hsym; subst hsym
    rw [exec_zero] at hexec; injection hexec with hp; injection hp with hρ hm; subst hρ; subst hm
    obtain ⟨hlt, hwf', hext, hev⟩ := mkZero_spec hinv.dagWf (layoutInitU64 L mem₀ dstP srcP src2P src3P)
    obtain ⟨h1, h2, h3, h4, h5⟩ := mkSafe dst (by simp [Inst.defs])
    have hinv1 := scalarInv_extend_dag hinv hwf' hext
    have hinv2 := scalarInv_set_reg hinv1 dst (st.dag.mkZero).1 hlt h1 h2 h3 h4 h5
    rw [hev] at hinv2; exact hinv2
  · rename_i dst src
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
    obtain ⟨id, hget, rfl⟩ := hsym
    simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨v, hv, rfl, rfl⟩ := hexec
    obtain ⟨hlt, hvEq⟩ := hinv.regsVal src id hget
    rw [hvEq] at hv; injection hv with hv; subst hv
    obtain ⟨h1, h2, h3, h4, h5⟩ := mkSafe dst (by simp [Inst.defs])
    exact scalarInv_set_reg hinv dst id hlt h1 h2 h3 h4 h5
  · rename_i o dst src
    split at hsym
    · rename_i ho
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨id, hget, rfl⟩ := hsym
      simp only [Bool.or_eq_true, beq_iff_eq] at ho
      obtain ⟨v, hv, rfl, rfl⟩ := exec_mov64_reg_inv ho hexec
      obtain ⟨hlt, hvEq⟩ := hinv.regsVal src id hget
      rw [hvEq] at hv; injection hv with hv; subst hv
      obtain ⟨h1, h2, h3, h4, h5⟩ := mkSafe dst (by simp [Inst.defs])
      exact scalarInv_set_reg hinv dst id hlt h1 h2 h3 h4 h5
    · cases hsym
  · rename_i o dst c
    split at hsym
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, ho⟩ := hc
      injection hsym with hsym; subst hsym
      have ho' : o = mov64OI ∨ o = mov64MI ∨ o = mov32OI ∨ o = mov32MI := by
        rcases ho with ((h | h) | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      obtain ⟨rfl, rfl⟩ := exec_movImm_zero_inv ho' hexec
      obtain ⟨hlt, hwf', hext, hev⟩ := mkZero_spec hinv.dagWf (layoutInitU64 L mem₀ dstP srcP src2P src3P)
      obtain ⟨h1, h2, h3, h4, h5⟩ := mkSafe dst (by simp [Inst.defs])
      have hinv1 := scalarInv_extend_dag hinv hwf' hext
      have hinv2 := scalarInv_set_reg hinv1 dst (st.dag.mkZero).1 hlt h1 h2 h3 h4 h5
      rw [hev] at hinv2; exact hinv2
    · cases hsym
  · rename_i o dst am
    split at hsym
    · rename_i ho
      have ho' : o = mov64RM := beq_iff_eq.1 ho; subst ho'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨⟨id, st1⟩, hrm, rfl⟩ := hsym
      obtain ⟨addr, v, ha, hr, rfl, rfl⟩ := exec_mov64RM_load_inv hexec
      obtain ⟨hlt, hvEq, hinv1⟩ := symReadMem64_sound (st' := st1) hok hdstP hsrcP hsrc2P hsrc3P
        (fun h => hdisj1 h) (fun h => hdisj2 h) (fun h => hdisj3 h) hinv hrm ha hr
      obtain ⟨h1, h2, h3, h4, h5⟩ := mkSafe dst (by simp [Inst.defs])
      rw [hvEq]
      exact scalarInv_set_reg hinv1 dst id hlt h1 h2 h3 h4 h5
    · split at hsym
      · rename_i ho
        have ho' : o = leaRow := beq_iff_eq.1 ho; subst ho'
        split at hsym
        · rename_i a b
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨ia, hga, ib, hgb, rfl⟩ := hsym
          obtain ⟨va, vb, hva, hvb, rfl, rfl⟩ := exec_lea_add_inv hexec
          obtain ⟨hlta, hvaEq⟩ := hinv.regsVal a ia hga
          obtain ⟨hltb, hvbEq⟩ := hinv.regsVal b ib hgb
          rw [hvaEq] at hva; injection hva with hva; subst hva
          rw [hvbEq] at hvb; injection hvb with hvb; subst hvb
          obtain ⟨hlt, hwf', hext, hev⟩ := mkBin_spec hinv.dagWf .add hlta hltb (layoutInitU64 L mem₀ dstP srcP src2P src3P)
          obtain ⟨h1, h2, h3, h4, h5⟩ := mkSafe dst (by simp [Inst.defs])
          have hinv1 := scalarInv_extend_dag hinv hwf' hext
          have hinv2 := scalarInv_set_reg hinv1 dst (st.dag.mkBin .add ia ib).1 hlt h1 h2 h3 h4 h5
          simpa [hev, U64BinOp.eval] using hinv2
        · cases hsym
      · cases hsym
  · rename_i o am src
    split at hsym
    · rename_i ho
      have ho' : o = mov64MR := beq_iff_eq.1 ho; subst ho'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨⟨r, lane⟩, hld, id, hget, rfl⟩ := hsym
      obtain ⟨addr, vy, ha, hvy, hw, rfl⟩ := exec_mov64MR_store_inv hexec
      obtain ⟨hpermW, rfl⟩ := write_w64_iff.1 hw
      obtain ⟨hlt, hvyEq⟩ := hinv.regsVal src id hget
      rw [hvyEq] at hvy; injection hvy with hvy; subst hvy
      exact scalarInv_write_dst hok hdstP hinv hld ha hpermW hlt
    · cases hsym
  · rename_i o am c
    split at hsym
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨⟨r, lane⟩, hld, rfl⟩ := hsym
      obtain ⟨addr, ha, hw, rfl⟩ := exec_mov64MI_zero_store_inv hexec
      obtain ⟨hpermW, rfl⟩ := write_w64_iff.1 hw
      obtain ⟨hlt, hwf', hext, hev⟩ := mkZero_spec hinv.dagWf (layoutInitU64 L mem₀ dstP srcP src2P src3P)
      have hinv1 := scalarInv_extend_dag hinv hwf' hext
      have hinv2 := scalarInv_write_dst hok hdstP hinv1 hld ha hpermW hlt
      simpa [hev] using hinv2
    · cases hsym
  · rename_i o dst a b
    split at hsym
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hw, hsrc⟩, hform⟩ := hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨bop, hmn, ia, hga, ib, hgb, rfl⟩ := hsym
      obtain ⟨va, vb, hva, hvb, rfl, rfl⟩ := exec_alu64_rr_inv hw hsrc hform hmn hexec
      obtain ⟨hlta, hvaEq⟩ := hinv.regsVal a ia hga
      obtain ⟨hltb, hvbEq⟩ := hinv.regsVal b ib hgb
      rw [hvaEq] at hva; injection hva with hva; subst hva
      rw [hvbEq] at hvb; injection hvb with hvb; subst hvb
      obtain ⟨hlt, hwf', hext, hev⟩ := mkBin_spec hinv.dagWf bop hlta hltb (layoutInitU64 L mem₀ dstP srcP src2P src3P)
      obtain ⟨h1, h2, h3, h4, h5⟩ := mkSafe dst (by simp [Inst.defs])
      have hinv1 := scalarInv_extend_dag hinv hwf' hext
      have hinv2 := scalarInv_set_reg hinv1 dst (st.dag.mkBin bop ia ib).1 hlt h1 h2 h3 h4 h5
      simpa [hev] using hinv2
    · cases hsym
  · rename_i o dst a am
    split at hsym
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hw, hsrc⟩, hform⟩ := hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨bop, hmn, ia, hga, ⟨ib, st1⟩, hrm, rfl⟩ := hsym
      obtain ⟨va, addr, vb, hva, ha, hr, rfl, rfl⟩ := exec_alu64_rm_inv hw hsrc hform hmn hexec
      obtain ⟨hlta, hvaEq⟩ := hinv.regsVal a ia hga
      rw [hvaEq] at hva; injection hva with hva; subst hva
      obtain ⟨hltb, hvbEq, hinv1⟩ := symReadMem64_sound (st' := st1) hok hdstP hsrcP hsrc2P hsrc3P
        (fun h => hdisj1 h) (fun h => hdisj2 h) (fun h => hdisj3 h) hinv hrm ha hr
      have hdagEq : st1.dag = st.dag := by
        unfold symReadMem64 at hrm
        cases h1 : L.lookupDstLane am <;> rw [h1] at hrm
        · cases h2 : L.lookupSrcWord am <;> rw [h2] at hrm
          · cases h3 : L.lookupSrc2Word am <;> rw [h3] at hrm
            · cases h4 : L.lookupSrc3Word am <;> rw [h4] at hrm
              · cases hrm
              · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                obtain ⟨_, _, _, rfl⟩ := hrm; rfl
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
              obtain ⟨_, _, _, rfl⟩ := hrm; rfl
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
            obtain ⟨_, _, _, rfl⟩ := hrm; rfl
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
          obtain ⟨_, _, _, rfl⟩ := hrm; rfl
      have hlta1 : ia < st1.dag.size := by rw [hdagEq]; exact hlta
      obtain ⟨hlt, hwf', hext, hev⟩ := mkBin_spec hinv1.dagWf bop hlta1 hltb (layoutInitU64 L mem₀ dstP srcP src2P src3P)
      obtain ⟨h1, h2, h3, h4, h5⟩ := mkSafe dst (by simp [Inst.defs])
      have hinv2 := scalarInv_extend_dag hinv1 hwf' hext
      have hinv3 := scalarInv_set_reg hinv2 dst (st1.dag.mkBin bop ia ib).1 hlt h1 h2 h3 h4 h5
      rw [hvbEq, ← hdagEq]
      rw [hev] at hinv3; exact hinv3
    · cases hsym
  · cases hsym

theorem symExecScalarU64_sound {L : LayoutU64} {slice : List (Inst VReg)} {dead : List VReg}
    {sc : SymScalarU64} {ρ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx dstP srcP src2P src3P : Word}
    (hok : L.ok = true)
    (hdead : defsInDead slice dead = true)
    (hdstSafe : L.dst.safe slice dead = true)
    (hsrcSafe : (L.srcCount == 0 || L.src.safe slice dead) = true)
    (hsrc2Safe : (L.src2Count == 0 || L.src2.safe slice dead) = true)
    (hsrc3Safe : (L.src3Count == 0 || L.src3.safe slice dead) = true)
    (hdstP : evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hsrc3P : L.src3Count = 0 ∨ evalPrefix ρ₀ ctx L.src3 = some src3P)
    (hdisj1 : sc.srcReadAfterDstWrite = true → DstRegionDisjointU64 L dstP srcP L.srcDisp0 L.srcCount)
    (hdisj2 : sc.src2ReadAfterDstWrite = true → DstRegionDisjointU64 L dstP src2P L.src2Disp0 L.src2Count)
    (hdisj3 : sc.src3ReadAfterDstWrite = true → DstRegionDisjointU64 L dstP src3P L.src3Disp0 L.src3Count)
    (hsym : symExecScalarU64 L slice = some sc)
    (hexec : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P True True True sc ρ' mem' := by
  have hdead' : ∀ i ∈ slice, ∀ d ∈ i.defs, d ∈ dead := by
    intro i hi d hd
    have := List.all_eq_true.1 (List.all_eq_true.1 hdead i hi) d hd
    exact List.contains_iff_mem.1 this
  have hsafeOf : ∀ (p : AddrPrefix), p.safe slice dead = true →
      ∀ i ∈ slice, ∀ r ∈ p.uses, ∀ d ∈ i.defs, r ≠ d := by
    intro p hs i hi r hr d hd heq
    subst heq
    simp only [AddrPrefix.safe, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hs
    have hnd := (hs r hr).2 i hi
    have hmem : i.defs.contains r = true := List.contains_iff_mem.2 hd
    rw [hnd] at hmem; cases hmem
  have hdstS := hsafeOf L.dst hdstSafe
  have hsrcS : L.srcCount = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src.uses, ∀ d ∈ i.defs, r ≠ d := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrcSafe
    exact hsrcSafe.elim .inl (fun h => .inr (hsafeOf L.src h))
  have hsrc2S : L.src2Count = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src2.uses, ∀ d ∈ i.defs, r ≠ d := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrc2Safe
    exact hsrc2Safe.elim .inl (fun h => .inr (hsafeOf L.src2 h))
  have hsrc3S : L.src3Count = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src3.uses, ∀ d ∈ i.defs, r ≠ d := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrc3Safe
    exact hsrc3Safe.elim .inl (fun h => .inr (hsafeOf L.src3 h))
  unfold symExecScalarU64 at hsym
  obtain ⟨hwf0, _, hdstSz0, hsrcSz0, hsrc2Sz0, hsrc3Sz0, hdstEv0, hsrcEv0, hsrc2Ev0, hsrc3Ev0⟩ :=
    initDagU64_spec L.dstRows.size L.srcCount L.src2Count L.src3Count
      (layoutInitU64 L mem₀ dstP srcP src2P src3P)
  have hinv0 : ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P True True True
      { dag := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).1
        regs := []
        dstMem := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).2.1
        srcNodes := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).2.2.1
        src2Nodes := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).2.2.2.1
        src3Nodes := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).2.2.2.2
        dstReadMask := Array.replicate L.dstRows.size (Row2.replicate false)
        dstWriteMask := Array.replicate L.dstRows.size (Row2.replicate false)
        srcReadMask := Array.replicate L.srcCount false
        src2ReadMask := Array.replicate L.src2Count false
        src3ReadMask := Array.replicate L.src3Count false
        seenDstWrite := false
        srcReadAfterDstWrite := false
        src2ReadAfterDstWrite := false
        src3ReadAfterDstWrite := false } ρ₀ mem₀ :=
    { dagWf := hwf0
      dagExt := DagExtU64.refl _
      dstMemSz := hdstSz0
      srcNodesSz := hsrcSz0
      src2NodesSz := hsrc2Sz0
      src3NodesSz := hsrc3Sz0
      dstReadSz := by simp
      dstWriteSz := by simp
      srcReadSz := by simp
      src2ReadSz := by simp
      src3ReadSz := by simp
      dstPre := fun _ _ => rfl
      srcPre := .inr fun _ _ => rfl
      src2Pre := .inr fun _ _ => rfl
      src3Pre := .inr fun _ _ => rfl
      envDead := fun _ _ => rfl
      perms := ⟨rfl, rfl⟩
      srcNodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrcEv0 k hk
        refine ⟨hlt, hev.trans ?_⟩
        unfold layoutInitU64
        have h1 : ¬ 2 * L.dstRows.size + k < 2 * L.dstRows.size := by omega
        have h2 : 2 * L.dstRows.size + k < 2 * L.dstRows.size + L.srcCount := by omega
        simp [h1, h2]
      src2NodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrc2Ev0 k hk
        refine ⟨hlt, hev.trans ?_⟩
        unfold layoutInitU64
        have h1 : ¬ 2 * L.dstRows.size + L.srcCount + k < 2 * L.dstRows.size := by omega
        have h2 : ¬ 2 * L.dstRows.size + L.srcCount + k < 2 * L.dstRows.size + L.srcCount := by omega
        have h3 : 2 * L.dstRows.size + L.srcCount + k < 2 * L.dstRows.size + L.srcCount + L.src2Count := by omega
        simp [h1, h2, h3]
      src3NodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrc3Ev0 k hk
        refine ⟨hlt, hev.trans ?_⟩
        unfold layoutInitU64
        have h1 : ¬ 2 * L.dstRows.size + L.srcCount + L.src2Count + k < 2 * L.dstRows.size := by omega
        have h2 : ¬ 2 * L.dstRows.size + L.srcCount + L.src2Count + k < 2 * L.dstRows.size + L.srcCount := by omega
        have h3 : ¬ 2 * L.dstRows.size + L.srcCount + L.src2Count + k < 2 * L.dstRows.size + L.srcCount + L.src2Count := by omega
        simp [h1, h2, h3]
      regsVal := fun _ _ h => by simp [SymRegsU64.get?] at h
      dstMemVal := fun r hr l => by
        obtain ⟨hlt, hev⟩ := hdstEv0 r hr l
        refine ⟨hlt, ?_⟩
        rw [hev]; unfold layoutInitU64
        have hl := l.isLt
        have h1 : 2 * r + l.val < 2 * L.dstRows.size := by omega
        simp only [h1, ↓reduceIte, show (2 * r + l.val) / 2 = r by omega, show (2 * r + l.val) % 2 = l.val by omega]
      memOutside := fun _ _ => rfl
      memUnwritten := fun _ => rfl
      dstReadPerm := fun r hr l hm => by simp [Row2.get, Row2.replicate] at hm
      dstWritePerm := fun r hr l hm => by simp [Row2.get, Row2.replicate] at hm
      srcReadPerm := fun k hk hm => by simp at hm
      src2ReadPerm := fun k hk hm => by simp at hm
      src3ReadPerm := fun k hk hm => by simp at hm }
  suffices ∀ (is : List (Inst VReg)) (st : SymScalarU64) (ρ : Env) (mem : Memory),
      (∀ i ∈ is, ∀ d ∈ i.defs, d ∈ dead) →
      (∀ i ∈ is, ∀ r ∈ L.dst.uses, ∀ d ∈ i.defs, r ≠ d) →
      (L.srcCount = 0 ∨ ∀ i ∈ is, ∀ r ∈ L.src.uses, ∀ d ∈ i.defs, r ≠ d) →
      (L.src2Count = 0 ∨ ∀ i ∈ is, ∀ r ∈ L.src2.uses, ∀ d ∈ i.defs, r ≠ d) →
      (L.src3Count = 0 ∨ ∀ i ∈ is, ∀ r ∈ L.src3.uses, ∀ d ∈ i.defs, r ≠ d) →
      ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P True True True st ρ mem →
      is.foldlM (symStepScalarU64 L) st = some sc →
      execSeq ρ mem ctx is = some (ρ', mem') →
      ScalarInvU64 L dead ρ₀ mem₀ ctx dstP srcP src2P src3P True True True sc ρ' mem' by
    exact this slice _ ρ₀ mem₀ hdead' hdstS hsrcS hsrc2S hsrc3S hinv0 hsym hexec
  intro is; induction is with
  | nil =>
      intro st ρ mem _ _ _ _ _ hinv hs he
      simp only [List.foldlM_nil, pure, Option.some.injEq] at hs; subst hs
      simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; exact hinv
  | cons i rest ih =>
      intro st ρ mem hd hds hss hs2s hs3s hinv hs he
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
      obtain ⟨st1, hstep, hrest⟩ := hs
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ρ1, mem1⟩, hex1, hexRest⟩ := he
      have hmono := foldlM_scalar_mono hrest
      have hinv1 := symStepScalarU64_sound hok hdstP hsrcP hsrc2P hsrc3P
        (fun h => hdisj1 (hmono.srcAfter h))
        (fun h => hdisj2 (hmono.src2After h))
        (fun h => hdisj3 (hmono.src3After h))
        (hd i List.mem_cons_self)
        (hds i List.mem_cons_self)
        (hss.elim .inl (fun h => .inr (h i List.mem_cons_self)))
        (hs2s.elim .inl (fun h => .inr (h i List.mem_cons_self)))
        (hs3s.elim .inl (fun h => .inr (h i List.mem_cons_self)))
        hinv hstep hex1
      exact ih st1 ρ1 mem1
        (fun j hj => hd j (List.mem_cons_of_mem _ hj))
        (fun j hj => hds j (List.mem_cons_of_mem _ hj))
        (hss.elim .inl (fun h => .inr fun j hj => h j (List.mem_cons_of_mem _ hj)))
        (hs2s.elim .inl (fun h => .inr fun j hj => h j (List.mem_cons_of_mem _ hj)))
        (hs3s.elim .inl (fun h => .inr fun j hj => h j (List.mem_cons_of_mem _ hj)))
        hinv1 hrest hexRest

/-! ### Prefix-definedness extraction from scalar execution -/

private theorem amode_defined_of_prefix_safe {ρ₀ ρ : Env} {ctx : Word} {p : AddrPrefix} {am : Amode VReg}
    (hb : am.base = p.base) (hi : am.index = p.index)
    (hpre : ∀ r ∈ p.uses, ρ[r]? = ρ₀[r]?)
    (ha : ∃ addr, evalAmode ρ ctx am = some addr) :
    ∃ pv, evalPrefix ρ₀ ctx p = some pv := by
  obtain ⟨addr, ha⟩ := ha
  rw [amode_eq_prefix_amode hb hi] at ha
  cases p with | mk pb pi =>
  simp only [AddrPrefix.amode, evalAmode] at ha
  have hbase : ∃ bv, evalBase ρ₀ ctx pb = some bv := by
    cases pb with
    | none => exact ⟨0, rfl⟩
    | some b0 =>
        cases b0 with
        | ctx => exact ⟨ctx, rfl⟩
        | r r =>
            have hru : r ∈ (AddrPrefix.mk (some (.r r)) pi).uses := by
              cases pi <;> simp [AddrPrefix.uses]
            simp only [evalBase, ← hpre r hru]
            cases hr : ρ[r]? with
            | none => simp [hr] at ha
            | some v => exact ⟨v, rfl⟩
  obtain ⟨bv, hbv⟩ := hbase
  cases pi with
  | none => exact ⟨bv, by simp [evalPrefix, hbv]⟩
  | some p0 =>
      rcases p0 with ⟨r, sc⟩
      have hru : r ∈ (AddrPrefix.mk pb (some (r, sc))).uses := by
        cases pb with
        | none => simp [AddrPrefix.uses]
        | some b0 => cases b0 <;> simp [AddrPrefix.uses]
      cases hr : ρ[r]? with
      | none =>
          cases pb with
          | none => simp [hr] at ha
          | some b0 => cases b0 <;> simp [hr] at ha
      | some v =>
          have hr0 : ρ₀[r]? = some v := (hpre r hru).symm.trans hr
          exact ⟨bv + v * sc.word, by simp [evalPrefix, hbv, hr0]⟩

theorem prefixes_defined_of_scalar_u64 {L : LayoutU64} {slice : List (Inst VReg)} {dead : List VReg}
    {sc : SymScalarU64} {ρ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word}
    (hdstSafe : L.dst.safe slice dead = true)
    (hsrcSafe : (L.srcCount == 0 || L.src.safe slice dead) = true)
    (hsrc2Safe : (L.src2Count == 0 || L.src2.safe slice dead) = true)
    (hsrc3Safe : (L.src3Count == 0 || L.src3.safe slice dead) = true)
    (hdstTouched : ∃ r < L.dstRows.size,
      (sc.dstReadMask.getD r (Row2.replicate false)).lo = true ∨
      (sc.dstReadMask.getD r (Row2.replicate false)).hi = true ∨
      (sc.dstWriteMask.getD r (Row2.replicate false)).lo = true ∨
      (sc.dstWriteMask.getD r (Row2.replicate false)).hi = true)
    (hsrcTouched : L.srcCount = 0 ∨ ∃ k < L.srcCount, sc.srcReadMask.getD k false = true)
    (hsrc2Touched : L.src2Count = 0 ∨ ∃ k < L.src2Count, sc.src2ReadMask.getD k false = true)
    (hsrc3Touched : L.src3Count = 0 ∨ ∃ k < L.src3Count, sc.src3ReadMask.getD k false = true)
    (hsym : symExecScalarU64 L slice = some sc)
    (hexec : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    (∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP) ∧
    (L.srcCount = 0 ∨ ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP) ∧
    (L.src2Count = 0 ∨ ∃ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P) ∧
    (L.src3Count = 0 ∨ ∃ src3P, evalPrefix ρ₀ ctx L.src3 = some src3P) := by
  have hsafeOf : ∀ (p : AddrPrefix), p.safe slice dead = true →
      ∀ i ∈ slice, ∀ r ∈ p.uses, ∀ d ∈ i.defs, r ≠ d := by
    intro p hs i hi r hr d hd heq; subst heq
    simp only [AddrPrefix.safe, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hs
    have hnd := (hs r hr).2 i hi
    have hmem : i.defs.contains r = true := List.contains_iff_mem.2 hd
    rw [hnd] at hmem; cases hmem
  have hdstS := hsafeOf L.dst hdstSafe
  have hsrcS : L.srcCount = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src.uses, ∀ d ∈ i.defs, r ≠ d := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrcSafe
    exact hsrcSafe.elim .inl (fun h => .inr (hsafeOf L.src h))
  have hsrc2S : L.src2Count = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src2.uses, ∀ d ∈ i.defs, r ≠ d := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrc2Safe
    exact hsrc2Safe.elim .inl (fun h => .inr (hsafeOf L.src2 h))
  have hsrc3S : L.src3Count = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src3.uses, ∀ d ∈ i.defs, r ≠ d := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrc3Safe
    exact hsrc3Safe.elim .inl (fun h => .inr (hsafeOf L.src3 h))
  have hstepPres : ∀ (inst : Inst VReg) (st st' : SymScalarU64) (ρ1 ρ2 : Env) (m1 m2 : Memory) (p : AddrPrefix),
      (∀ r ∈ p.uses, ∀ d ∈ inst.defs, r ≠ d) →
      (∀ r ∈ p.uses, ρ1[r]? = ρ₀[r]?) →
      symStepScalarU64 L st inst = some st' →
      Inst.exec ρ1 m1 ctx inst = some (ρ2, m2) →
      ∀ r ∈ p.uses, ρ2[r]? = ρ₀[r]? := by
    intro inst st st' ρ1 ρ2 m1 m2 p hsafe hpre hs he r hr
    unfold symStepScalarU64 at hs
    split at hs
    · rename_i dst
      rw [exec_zero] at he; injection he with hp; injection hp with hρ _; subst hρ
      rw [env_insert_ne (Ne.symm (hsafe r hr dst (by simp [Inst.defs])))]; exact hpre r hr
    · rename_i dst src
      simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨_, _, rfl, _⟩ := he
      rw [env_insert_ne (Ne.symm (hsafe r hr dst (by simp [Inst.defs])))]; exact hpre r hr
    · rename_i o dst src
      split at hs
      · rename_i ho; simp only [Bool.or_eq_true, beq_iff_eq] at ho
        obtain ⟨_, _, rfl, _⟩ := exec_mov64_reg_inv ho he
        rw [env_insert_ne (Ne.symm (hsafe r hr dst (by simp [Inst.defs])))]; exact hpre r hr
      · cases hs
    · rename_i o dst c
      split at hs
      · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ho⟩ := hc
        have ho' : o = mov64OI ∨ o = mov64MI ∨ o = mov32OI ∨ o = mov32MI := by
          rcases ho with ((h | h) | h) | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        obtain ⟨rfl, _⟩ := exec_movImm_zero_inv ho' he
        rw [env_insert_ne (Ne.symm (hsafe r hr dst (by simp [Inst.defs])))]; exact hpre r hr
      · cases hs
    · rename_i o dst am
      split at hs
      · rename_i ho; have ho' : o = mov64RM := beq_iff_eq.1 ho; subst ho'
        obtain ⟨_, _, _, _, rfl, _⟩ := exec_mov64RM_load_inv he
        rw [env_insert_ne (Ne.symm (hsafe r hr dst (by simp [Inst.defs])))]; exact hpre r hr
      · split at hs
        · rename_i ho; have ho' : o = leaRow := beq_iff_eq.1 ho; subst ho'
          split at hs
          · obtain ⟨_, _, _, _, rfl, _⟩ := exec_lea_add_inv he
            rw [env_insert_ne (Ne.symm (hsafe r hr dst (by simp [Inst.defs])))]; exact hpre r hr
          · cases hs
        · cases hs
    · rename_i o am src
      split at hs
      · rename_i ho; have ho' : o = mov64MR := beq_iff_eq.1 ho; subst ho'
        obtain ⟨_, _, _, _, _, rfl⟩ := exec_mov64MR_store_inv he
        exact hpre r hr
      · cases hs
    · rename_i o am c
      split at hs
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨_, _, _, rfl⟩ := exec_mov64MI_zero_store_inv he
        exact hpre r hr
      · cases hs
    · rename_i o dst a b
      split at hs
      · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hw, hsrc⟩, hform⟩ := hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
        obtain ⟨bop, hmn, _⟩ := hs
        obtain ⟨_, _, _, _, rfl, _⟩ := exec_alu64_rr_inv hw hsrc hform hmn he
        rw [env_insert_ne (Ne.symm (hsafe r hr dst (by simp [Inst.defs])))]; exact hpre r hr
      · cases hs
    · rename_i o dst a am
      split at hs
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hw, hsrc⟩, hform⟩ := hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
        obtain ⟨bop, hmn, _⟩ := hs
        obtain ⟨_, _, _, _, _, _, rfl, _⟩ := exec_alu64_rm_inv hw hsrc hform hmn he
        rw [env_insert_ne (Ne.symm (hsafe r hr dst (by simp [Inst.defs])))]; exact hpre r hr
      · cases hs
    · cases hs
  -- Helper: if any mask bit flips from false to true during `foldlM`, the corresponding prefix is defined.
  have hmain : ∀ (is : List (Inst VReg)) (st : SymScalarU64) (ρ : Env) (mem : Memory),
      (∀ i ∈ is, ∀ r ∈ L.dst.uses, ∀ d ∈ i.defs, r ≠ d) →
      (L.srcCount = 0 ∨ ∀ i ∈ is, ∀ r ∈ L.src.uses, ∀ d ∈ i.defs, r ≠ d) →
      (L.src2Count = 0 ∨ ∀ i ∈ is, ∀ r ∈ L.src2.uses, ∀ d ∈ i.defs, r ≠ d) →
      (L.src3Count = 0 ∨ ∀ i ∈ is, ∀ r ∈ L.src3.uses, ∀ d ∈ i.defs, r ≠ d) →
      (∀ r ∈ L.dst.uses, ρ[r]? = ρ₀[r]?) →
      (L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, ρ[r]? = ρ₀[r]?) →
      (L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, ρ[r]? = ρ₀[r]?) →
      (L.src3Count = 0 ∨ ∀ r ∈ L.src3.uses, ρ[r]? = ρ₀[r]?) →
      st.dstReadMask.size = L.dstRows.size →
      st.dstWriteMask.size = L.dstRows.size →
      st.srcReadMask.size = L.srcCount →
      st.src2ReadMask.size = L.src2Count →
      st.src3ReadMask.size = L.src3Count →
      is.foldlM (symStepScalarU64 L) st = some sc →
      execSeq ρ mem ctx is = some (ρ', mem') →
      ((∃ r < L.dstRows.size,
        (sc.dstReadMask.getD r (Row2.replicate false)).lo = true ∧ (st.dstReadMask.getD r (Row2.replicate false)).lo = false ∨
        (sc.dstReadMask.getD r (Row2.replicate false)).hi = true ∧ (st.dstReadMask.getD r (Row2.replicate false)).hi = false ∨
        (sc.dstWriteMask.getD r (Row2.replicate false)).lo = true ∧ (st.dstWriteMask.getD r (Row2.replicate false)).lo = false ∨
        (sc.dstWriteMask.getD r (Row2.replicate false)).hi = true ∧ (st.dstWriteMask.getD r (Row2.replicate false)).hi = false) →
        ∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP) ∧
      ((∃ k < L.srcCount, sc.srcReadMask.getD k false = true ∧ st.srcReadMask.getD k false = false) →
        ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP) ∧
      ((∃ k < L.src2Count, sc.src2ReadMask.getD k false = true ∧ st.src2ReadMask.getD k false = false) →
        ∃ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P) ∧
      ((∃ k < L.src3Count, sc.src3ReadMask.getD k false = true ∧ st.src3ReadMask.getD k false = false) →
        ∃ src3P, evalPrefix ρ₀ ctx L.src3 = some src3P) := by
    intro is; induction is with
    | nil =>
        intro st ρ mem _ _ _ _ _ _ _ _ _ _ _ _ _ hs _
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hs; subst hs
        refine ⟨fun ⟨_, _, h⟩ => ?_,
                fun ⟨_, _, h1, h2⟩ => (by rw [h1] at h2; cases h2),
                fun ⟨_, _, h1, h2⟩ => (by rw [h1] at h2; cases h2),
                fun ⟨_, _, h1, h2⟩ => (by rw [h1] at h2; cases h2)⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1] at h2; cases h2)
    | cons i rest ih =>
        intro st ρ mem hds hss hs2s hs3s hdp hsp hs2p hs3p hsz1 hsz2 hsz3 hsz4 hsz5 hs he
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
        obtain ⟨st1, hstep, hrest⟩ := hs
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ρ1, mem1⟩, hex1, hexRest⟩ := he
        have hdp1 := hstepPres i st st1 ρ ρ1 mem mem1 L.dst (hds i List.mem_cons_self) hdp hstep hex1
        have hsp1 : L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, ρ1[r]? = ρ₀[r]? :=
          hss.elim .inl (fun h => hsp.elim .inl (fun hp => .inr (hstepPres i st st1 ρ ρ1 mem mem1 L.src (h i List.mem_cons_self) hp hstep hex1)))
        have hs2p1 : L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, ρ1[r]? = ρ₀[r]? :=
          hs2s.elim .inl (fun h => hs2p.elim .inl (fun hp => .inr (hstepPres i st st1 ρ ρ1 mem mem1 L.src2 (h i List.mem_cons_self) hp hstep hex1)))
        have hs3p1 : L.src3Count = 0 ∨ ∀ r ∈ L.src3.uses, ρ1[r]? = ρ₀[r]? :=
          hs3s.elim .inl (fun h => hs3p.elim .inl (fun hp => .inr (hstepPres i st st1 ρ ρ1 mem mem1 L.src3 (h i List.mem_cons_self) hp hstep hex1)))
        -- Size preservation & single-step flip extraction
        have hstepInfo :
            st1.dstReadMask.size = L.dstRows.size ∧
            st1.dstWriteMask.size = L.dstRows.size ∧
            st1.srcReadMask.size = L.srcCount ∧
            st1.src2ReadMask.size = L.src2Count ∧
            st1.src3ReadMask.size = L.src3Count ∧
            ((∃ r < L.dstRows.size,
              (st1.dstReadMask.getD r (Row2.replicate false)).lo = true ∧ (st.dstReadMask.getD r (Row2.replicate false)).lo = false ∨
              (st1.dstReadMask.getD r (Row2.replicate false)).hi = true ∧ (st.dstReadMask.getD r (Row2.replicate false)).hi = false ∨
              (st1.dstWriteMask.getD r (Row2.replicate false)).lo = true ∧ (st.dstWriteMask.getD r (Row2.replicate false)).lo = false ∨
              (st1.dstWriteMask.getD r (Row2.replicate false)).hi = true ∧ (st.dstWriteMask.getD r (Row2.replicate false)).hi = false) →
              ∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP) ∧
            ((∃ k < L.srcCount, st1.srcReadMask.getD k false = true ∧ st.srcReadMask.getD k false = false) →
              ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP) ∧
            ((∃ k < L.src2Count, st1.src2ReadMask.getD k false = true ∧ st.src2ReadMask.getD k false = false) →
              ∃ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P) ∧
            ((∃ k < L.src3Count, st1.src3ReadMask.getD k false = true ∧ st.src3ReadMask.getD k false = false) →
              ∃ src3P, evalPrefix ρ₀ ctx L.src3 = some src3P) := by
          have hnoChange : st1.dstReadMask = st.dstReadMask → st1.dstWriteMask = st.dstWriteMask →
              st1.srcReadMask = st.srcReadMask → st1.src2ReadMask = st.src2ReadMask → st1.src3ReadMask = st.src3ReadMask →
              st1.dstReadMask.size = L.dstRows.size ∧
              st1.dstWriteMask.size = L.dstRows.size ∧
              st1.srcReadMask.size = L.srcCount ∧
              st1.src2ReadMask.size = L.src2Count ∧
              st1.src3ReadMask.size = L.src3Count ∧
              ((∃ r < L.dstRows.size,
                (st1.dstReadMask.getD r (Row2.replicate false)).lo = true ∧ (st.dstReadMask.getD r (Row2.replicate false)).lo = false ∨
                (st1.dstReadMask.getD r (Row2.replicate false)).hi = true ∧ (st.dstReadMask.getD r (Row2.replicate false)).hi = false ∨
                (st1.dstWriteMask.getD r (Row2.replicate false)).lo = true ∧ (st.dstWriteMask.getD r (Row2.replicate false)).lo = false ∨
                (st1.dstWriteMask.getD r (Row2.replicate false)).hi = true ∧ (st.dstWriteMask.getD r (Row2.replicate false)).hi = false) →
                ∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP) ∧
              ((∃ k < L.srcCount, st1.srcReadMask.getD k false = true ∧ st.srcReadMask.getD k false = false) →
                ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP) ∧
              ((∃ k < L.src2Count, st1.src2ReadMask.getD k false = true ∧ st.src2ReadMask.getD k false = false) →
                ∃ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P) ∧
              ((∃ k < L.src3Count, st1.src3ReadMask.getD k false = true ∧ st.src3ReadMask.getD k false = false) →
                ∃ src3P, evalPrefix ρ₀ ctx L.src3 = some src3P) := fun e1 e2 e3 e4 e5 =>
            ⟨e1 ▸ hsz1, e2 ▸ hsz2, e3 ▸ hsz3, e4 ▸ hsz4, e5 ▸ hsz5,
             fun ⟨_, _, h⟩ => (by rw [e1, e2] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> (rw [a] at b; cases b)),
             fun ⟨_, _, a, b⟩ => (by rw [e3] at a; rw [a] at b; cases b),
             fun ⟨_, _, a, b⟩ => (by rw [e4] at a; rw [a] at b; cases b),
             fun ⟨_, _, a, b⟩ => (by rw [e5] at a; rw [a] at b; cases b)⟩
          have hrmInfo : ∀ (am : Amode VReg) (id : Nat) (stA : SymScalarU64),
              symReadMem64 L st am = some (id, stA) →
              (∃ addr, evalAmode ρ ctx am = some addr) →
              stA.dstReadMask.size = L.dstRows.size ∧
              stA.dstWriteMask.size = L.dstRows.size ∧
              stA.srcReadMask.size = L.srcCount ∧
              stA.src2ReadMask.size = L.src2Count ∧
              stA.src3ReadMask.size = L.src3Count ∧
              ((∃ r < L.dstRows.size,
                (stA.dstReadMask.getD r (Row2.replicate false)).lo = true ∧ (st.dstReadMask.getD r (Row2.replicate false)).lo = false ∨
                (stA.dstReadMask.getD r (Row2.replicate false)).hi = true ∧ (st.dstReadMask.getD r (Row2.replicate false)).hi = false ∨
                (stA.dstWriteMask.getD r (Row2.replicate false)).lo = true ∧ (st.dstWriteMask.getD r (Row2.replicate false)).lo = false ∨
                (stA.dstWriteMask.getD r (Row2.replicate false)).hi = true ∧ (st.dstWriteMask.getD r (Row2.replicate false)).hi = false) →
                ∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP) ∧
              ((∃ k < L.srcCount, stA.srcReadMask.getD k false = true ∧ st.srcReadMask.getD k false = false) →
                ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP) ∧
              ((∃ k < L.src2Count, stA.src2ReadMask.getD k false = true ∧ st.src2ReadMask.getD k false = false) →
                ∃ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P) ∧
              ((∃ k < L.src3Count, stA.src3ReadMask.getD k false = true ∧ st.src3ReadMask.getD k false = false) →
                ∃ src3P, evalPrefix ρ₀ ctx L.src3 = some src3P) := by
            intro am id stA hrm ha
            unfold symReadMem64 at hrm
            cases hld : L.lookupDstLane am with
            | some rl =>
                rcases rl with ⟨r0, l0⟩; rw [hld] at hrm
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                obtain ⟨_, _, _, rfl⟩ := hrm
                obtain ⟨hb, hi, hr0, _⟩ := lookupDstLaneU64_spec hld
                refine ⟨by rw [markMask2_size, hsz1],
                        hsz2, hsz3, hsz4, hsz5,
                        fun _ => amode_defined_of_prefix_safe hb hi hdp ha,
                        fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                        fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                        fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b)⟩
            | none =>
                rw [hld] at hrm
                cases hls1 : L.lookupSrcWord am with
                | some k0 =>
                    rw [hls1] at hrm
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                    obtain ⟨_, _, _, rfl⟩ := hrm
                    obtain ⟨hcnt, hb, hi, _, _⟩ := lookupWindowWord_spec hls1
                    refine ⟨hsz1, hsz2, by simp [hsz3], hsz4, hsz5,
                            fun ⟨_, _, h⟩ => (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> (rw [a] at b; cases b)),
                            fun _ => amode_defined_of_prefix_safe hb hi (hsp.resolve_left hcnt) ha,
                            fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                            fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b)⟩
                | none =>
                    rw [hls1] at hrm
                    cases hls2 : L.lookupSrc2Word am with
                    | some k0 =>
                        rw [hls2] at hrm
                        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                        obtain ⟨_, _, _, rfl⟩ := hrm
                        obtain ⟨hcnt, hb, hi, _, _⟩ := lookupWindowWord_spec hls2
                        refine ⟨hsz1, hsz2, hsz3, by simp [hsz4], hsz5,
                                fun ⟨_, _, h⟩ => (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> (rw [a] at b; cases b)),
                                fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                                fun _ => amode_defined_of_prefix_safe hb hi (hs2p.resolve_left hcnt) ha,
                                fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b)⟩
                    | none =>
                        rw [hls2] at hrm
                        cases hls3 : L.lookupSrc3Word am with
                        | some k0 =>
                            rw [hls3] at hrm
                            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                            obtain ⟨_, _, _, rfl⟩ := hrm
                            obtain ⟨hcnt, hb, hi, _, _⟩ := lookupWindowWord_spec hls3
                            refine ⟨hsz1, hsz2, hsz3, hsz4, by simp [hsz5],
                                    fun ⟨_, _, h⟩ => (by rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> (rw [a] at b; cases b)),
                                    fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                                    fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                                    fun _ => amode_defined_of_prefix_safe hb hi (hs3p.resolve_left hcnt) ha⟩
                        | none => rw [hls3] at hrm; cases hrm
          unfold symStepScalarU64 at hstep
          split at hstep
          · injection hstep with hstep; subst hstep; exact hnoChange rfl rfl rfl rfl rfl
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
            obtain ⟨_, _, rfl⟩ := hstep; exact hnoChange rfl rfl rfl rfl rfl
          · split at hstep
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
              obtain ⟨_, _, rfl⟩ := hstep; exact hnoChange rfl rfl rfl rfl rfl
            · cases hstep
          · split at hstep
            · injection hstep with hstep; subst hstep; exact hnoChange rfl rfl rfl rfl rfl
            · cases hstep
          · rename_i o dst am
            split at hstep
            · rename_i ho; have ho' : o = mov64RM := beq_iff_eq.1 ho; subst ho'
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
              obtain ⟨⟨id, stA⟩, hrm, rfl⟩ := hstep
              obtain ⟨addr, _, ha, _, _, _⟩ := exec_mov64RM_load_inv hex1
              exact hrmInfo am id stA hrm ⟨addr, ha⟩
            · split at hstep
              · split at hstep
                · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
                  obtain ⟨_, _, _, _, rfl⟩ := hstep; exact hnoChange rfl rfl rfl rfl rfl
                · cases hstep
              · cases hstep
          · rename_i o am src
            split at hstep
            · rename_i ho; have ho' : o = mov64MR := beq_iff_eq.1 ho; subst ho'
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
              obtain ⟨⟨r0, l0⟩, hld, _, _, rfl⟩ := hstep
              obtain ⟨addr, _, ha, _, _, _⟩ := exec_mov64MR_store_inv hex1
              obtain ⟨hb, hi, hr0, _⟩ := lookupDstLaneU64_spec hld
              refine ⟨hsz1, by rw [markMask2_size, hsz2], hsz3, hsz4, hsz5,
                      fun _ => amode_defined_of_prefix_safe hb hi hdp ⟨addr, ha⟩,
                      fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                      fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                      fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b)⟩
            · cases hstep
          · rename_i o am c
            split at hstep
            · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨rfl, rfl⟩ := hc
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
              obtain ⟨⟨r0, l0⟩, hld, rfl⟩ := hstep
              obtain ⟨addr, ha, _, _⟩ := exec_mov64MI_zero_store_inv hex1
              obtain ⟨hb, hi, hr0, _⟩ := lookupDstLaneU64_spec hld
              refine ⟨hsz1, by rw [markMask2_size, hsz2], hsz3, hsz4, hsz5,
                      fun _ => amode_defined_of_prefix_safe hb hi hdp ⟨addr, ha⟩,
                      fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                      fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b),
                      fun ⟨_, _, a, b⟩ => (by rw [a] at b; cases b)⟩
            · cases hstep
          · split at hstep
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
              obtain ⟨_, _, _, _, _, _, rfl⟩ := hstep; exact hnoChange rfl rfl rfl rfl rfl
            · cases hstep
          · rename_i o dst a am
            split at hstep
            · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨⟨hw, hsrc⟩, hform⟩ := hc
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
              obtain ⟨bop, hmn, _, _, ⟨id, stA⟩, hrm, rfl⟩ := hstep
              obtain ⟨_, addr, _, _, ha, _, _, _⟩ := exec_alu64_rm_inv hw hsrc hform hmn hex1
              exact hrmInfo am id stA hrm ⟨addr, ha⟩
            · cases hstep
          · cases hstep
        obtain ⟨hs1, hs2, hs3, hs4, hs5, hfDst, hfS1, hfS2, hfS3⟩ := hstepInfo
        obtain ⟨hrDst, hrS1, hrS2, hrS3⟩ := ih st1 ρ1 mem1
          (fun j hj => hds j (List.mem_cons_of_mem _ hj))
          (hss.elim .inl (fun h => .inr fun j hj => h j (List.mem_cons_of_mem _ hj)))
          (hs2s.elim .inl (fun h => .inr fun j hj => h j (List.mem_cons_of_mem _ hj)))
          (hs3s.elim .inl (fun h => .inr fun j hj => h j (List.mem_cons_of_mem _ hj)))
          hdp1 hsp1 hs2p1 hs3p1 hs1 hs2 hs3 hs4 hs5 hrest hexRest
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨r, hr, h⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases hmid : (st1.dstReadMask.getD r (Row2.replicate false)).lo
            · exact hrDst ⟨r, hr, .inl ⟨h1, hmid⟩⟩
            · exact hfDst ⟨r, hr, .inl ⟨hmid, h2⟩⟩
          · cases hmid : (st1.dstReadMask.getD r (Row2.replicate false)).hi
            · exact hrDst ⟨r, hr, .inr (.inl ⟨h1, hmid⟩)⟩
            · exact hfDst ⟨r, hr, .inr (.inl ⟨hmid, h2⟩)⟩
          · cases hmid : (st1.dstWriteMask.getD r (Row2.replicate false)).lo
            · exact hrDst ⟨r, hr, .inr (.inr (.inl ⟨h1, hmid⟩))⟩
            · exact hfDst ⟨r, hr, .inr (.inr (.inl ⟨hmid, h2⟩))⟩
          · cases hmid : (st1.dstWriteMask.getD r (Row2.replicate false)).hi
            · exact hrDst ⟨r, hr, .inr (.inr (.inr ⟨h1, hmid⟩))⟩
            · exact hfDst ⟨r, hr, .inr (.inr (.inr ⟨hmid, h2⟩))⟩
        · rintro ⟨k, hk, h1, h2⟩
          cases hmid : st1.srcReadMask.getD k false
          · exact hrS1 ⟨k, hk, h1, hmid⟩
          · exact hfS1 ⟨k, hk, hmid, h2⟩
        · rintro ⟨k, hk, h1, h2⟩
          cases hmid : st1.src2ReadMask.getD k false
          · exact hrS2 ⟨k, hk, h1, hmid⟩
          · exact hfS2 ⟨k, hk, hmid, h2⟩
        · rintro ⟨k, hk, h1, h2⟩
          cases hmid : st1.src3ReadMask.getD k false
          · exact hrS3 ⟨k, hk, h1, hmid⟩
          · exact hfS3 ⟨k, hk, hmid, h2⟩
  unfold symExecScalarU64 at hsym
  obtain ⟨hd, hs1, hs2, hs3⟩ := hmain slice _ ρ₀ mem₀ hdstS hsrcS hsrc2S hsrc3S
    (fun _ _ => rfl) (.inr fun _ _ => rfl) (.inr fun _ _ => rfl) (.inr fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp) (by simp) hsym hexec
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, ht⟩ := hdstTouched
    refine hd ⟨r, hr, ?_⟩
    have hf0 : ((Array.replicate L.dstRows.size (Row2.replicate false)).getD r (Row2.replicate false)) = Row2.replicate false := by
      simp [Array.getD, hr]
    rcases ht with h | h | h | h
    · exact .inl ⟨h, by rw [hf0]; rfl⟩
    · exact .inr (.inl ⟨h, by rw [hf0]; rfl⟩)
    · exact .inr (.inr (.inl ⟨h, by rw [hf0]; rfl⟩))
    · exact .inr (.inr (.inr ⟨h, by rw [hf0]; rfl⟩))
  · rcases hsrcTouched with h0 | ⟨k, hk, ht⟩
    · exact .inl h0
    · exact .inr (hs1 ⟨k, hk, ht, by simp [Array.getD, hk]⟩)
  · rcases hsrc2Touched with h0 | ⟨k, hk, ht⟩
    · exact .inl h0
    · exact .inr (hs2 ⟨k, hk, ht, by simp [Array.getD, hk]⟩)
  · rcases hsrc3Touched with h0 | ⟨k, hk, ht⟩
    · exact .inl h0
    · exact .inr (hs3 ⟨k, hk, ht, by simp [Array.getD, hk]⟩)

/-! ## 4. Vector `u64×2` execution, `VecInvU64` & `validateU64Slice_sound` -/

private theorem xmmIndex_lt (r : XMM) : X86.xmmIndex r < 16 := by
  cases r <;> decide

private theorem xmmIndex_inj {a b : XMM} (h : X86.xmmIndex a = X86.xmmIndex b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem symXmm2Get_set_self (xs : Array (Option (Row2 Nat))) (hsz : xs.size = 16)
    (r : XMM) (v : Row2 Nat) :
    symXmm2Get (symXmm2Set xs r v) r = some v := by
  unfold symXmm2Get symXmm2Set
  have hlt : X86.xmmIndex r < xs.size := by rw [hsz]; exact xmmIndex_lt r
  rw [Array.getElem?_eq_getElem (by simp [hlt]), array_get_set!_self _ _ _ hlt]
  rfl

private theorem symXmm2Get_set_ne (xs : Array (Option (Row2 Nat))) (hsz : xs.size = 16)
    {r r' : XMM} (hne : r ≠ r') (v : Row2 Nat) :
    symXmm2Get (symXmm2Set xs r v) r' = symXmm2Get xs r' := by
  unfold symXmm2Get symXmm2Set
  have hlt' : X86.xmmIndex r' < xs.size := by rw [hsz]; exact xmmIndex_lt r'
  have hidxNe : X86.xmmIndex r ≠ X86.xmmIndex r' := fun e => hne (xmmIndex_inj e)
  rw [Array.getElem?_eq_getElem (by simp [hlt']), Array.getElem?_eq_getElem hlt',
      array_get_set!_ne _ _ _ _ hlt' hidxNe]

private theorem xmms_get_set_self (xmms : X86.Xmms) (hsz : xmms.size = 16)
    (r : XMM) (v : Option Vec128) :
    (xmms.set r v).get r = v := by
  unfold X86.Xmms.set X86.Xmms.get
  have hlt : X86.xmmIndex r < xmms.size := by rw [hsz]; exact xmmIndex_lt r
  rw [Array.getElem?_eq_getElem (by simp [hlt]), array_get_set!_self _ _ _ hlt]
  rfl

private theorem xmms_get_set_ne (xmms : X86.Xmms) (hsz : xmms.size = 16)
    {r r' : XMM} (hne : r ≠ r') (v : Option Vec128) :
    (xmms.set r v).get r' = xmms.get r' := by
  unfold X86.Xmms.set X86.Xmms.get
  have hlt' : X86.xmmIndex r' < xmms.size := by rw [hsz]; exact xmmIndex_lt r'
  have hidxNe : X86.xmmIndex r ≠ X86.xmmIndex r' := fun e => hne (xmmIndex_inj e)
  rw [Array.getElem?_eq_getElem (by simp [hlt']), Array.getElem?_eq_getElem hlt',
      array_get_set!_ne _ _ _ _ hlt' hidxNe]

private theorem xmms_set_size (xmms : X86.Xmms) (r : XMM) (v : Option Vec128) :
    (xmms.set r v).size = xmms.size := by
  unfold X86.Xmms.set; simp

private structure VecMonoU64 (L : LayoutU64) (st st' : SymVecU64) : Prop where
  dstRead : ∀ r < L.dstRows.size, st.dstReadRows.getD r false = true → st'.dstReadRows.getD r false = true
  dstWrite : ∀ r < L.dstRows.size, st.dstWriteRows.getD r false = true → st'.dstWriteRows.getD r false = true
  srcRead : ∀ k < L.srcCount, st.srcReadMask.getD k false = true → st'.srcReadMask.getD k false = true
  src2Read : ∀ k < L.src2Count, st.src2ReadMask.getD k false = true → st'.src2ReadMask.getD k false = true
  src3Read : ∀ k < L.src3Count, st.src3ReadMask.getD k false = true → st'.src3ReadMask.getD k false = true
  seenStore : st.seenDstStore = true → st'.seenDstStore = true
  srcAfter : st.srcLoadAfterDstStore = true → st'.srcLoadAfterDstStore = true
  src2After : st.src2LoadAfterDstStore = true → st'.src2LoadAfterDstStore = true
  src3After : st.src3LoadAfterDstStore = true → st'.src3LoadAfterDstStore = true

private theorem VecMonoU64.refl (L : LayoutU64) (st : SymVecU64) : VecMonoU64 L st st :=
  ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, id, id, id, id⟩

private theorem VecMonoU64.trans {L : LayoutU64} {a b c : SymVecU64}
    (h1 : VecMonoU64 L a b) (h2 : VecMonoU64 L b c) : VecMonoU64 L a c :=
  ⟨fun r hr => h2.dstRead r hr ∘ h1.dstRead r hr,
   fun r hr => h2.dstWrite r hr ∘ h1.dstWrite r hr,
   fun k hk => h2.srcRead k hk ∘ h1.srcRead k hk,
   fun k hk => h2.src2Read k hk ∘ h1.src2Read k hk,
   fun k hk => h2.src3Read k hk ∘ h1.src3Read k hk,
   h2.seenStore ∘ h1.seenStore,
   h2.srcAfter ∘ h1.srcAfter,
   h2.src2After ∘ h1.src2After,
   h2.src3After ∘ h1.src3After⟩

private theorem getD_set!_bool_mono (a : Array Bool) (i j : Nat) (hj : j < a.size)
    (h : a.getD j false = true) : (a.set! i true).getD j false = true := by
  by_cases hij : i = j
  · subst hij; exact array_getD_set!_self a i true false hj
  · rw [array_getD_set!_ne a i j true false hij]; exact h

private theorem getD_markRange2_mono (a : Array Bool) (k j : Nat) (hj : j < a.size)
    (h : a.getD j false = true) : (markRange2 a k).getD j false = true := by
  unfold markRange2
  have h1 := getD_set!_bool_mono a k j hj h
  exact getD_set!_bool_mono (a.set! k true) (k + 1) j (by simp [hj]) h1

private theorem symStepVecU64_mono {L : LayoutU64} {st st' : SymVecU64} {vi : VecInst VReg}
    (hszR : st.dstReadRows.size = L.dstRows.size)
    (hszW : st.dstWriteRows.size = L.dstRows.size)
    (hsz1 : st.srcReadMask.size = L.srcCount)
    (hsz2 : st.src2ReadMask.size = L.src2Count)
    (hsz3 : st.src3ReadMask.size = L.src3Count)
    (h : symStepVecU64 L st vi = some st') :
    st'.dstReadRows.size = L.dstRows.size ∧
    st'.dstWriteRows.size = L.dstRows.size ∧
    st'.srcReadMask.size = L.srcCount ∧
    st'.src2ReadMask.size = L.src2Count ∧
    st'.src3ReadMask.size = L.src3Count ∧
    VecMonoU64 L st st' := by
  cases vi with
  | vload128 dst src =>
      simp only [symStepVecU64] at h
      cases h1 : L.lookupDstRow src with
      | some r =>
          rw [h1] at h
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          refine ⟨by simp [hszR], hszW, hsz1, hsz2, hsz3,
            ⟨fun r' hr' hm => getD_set!_bool_mono _ r r' (by omega) hm,
             fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, id, id, id, id⟩⟩
      | none =>
          rw [h1] at h
          cases h2 : L.lookupSrcRow src with
          | some k =>
              rw [h2] at h
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
              obtain ⟨_, _, rfl⟩ := h
              refine ⟨hszR, hszW, by simp [markRange2, hsz1], hsz2, hsz3,
                ⟨fun _ _ => id, fun _ _ => id,
                 fun k' hk' hm => getD_markRange2_mono _ k k' (by omega) hm,
                 fun _ _ => id, fun _ _ => id, id, fun ha => by simp [ha], id, id⟩⟩
          | none =>
              rw [h2] at h
              cases h3 : L.lookupSrc2Row src with
              | some k =>
                  rw [h3] at h
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                  obtain ⟨_, _, rfl⟩ := h
                  refine ⟨hszR, hszW, hsz1, by simp [markRange2, hsz2], hsz3,
                    ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id,
                     fun k' hk' hm => getD_markRange2_mono _ k k' (by omega) hm,
                     fun _ _ => id, id, id, fun ha => by simp [ha], id⟩⟩
              | none =>
                  rw [h3] at h
                  cases h4 : L.lookupSrc3Row src with
                  | some k =>
                      rw [h4] at h
                      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                      obtain ⟨_, _, rfl⟩ := h
                      refine ⟨hszR, hszW, hsz1, hsz2, by simp [markRange2, hsz3],
                        ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id,
                         fun k' hk' hm => getD_markRange2_mono _ k k' (by omega) hm,
                         id, id, id, fun ha => by simp [ha]⟩⟩
                  | none => rw [h4] at h; cases h
  | vstore128 dst src =>
      simp only [symStepVecU64] at h
      simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, r, _, _, _, rfl⟩ := h
      refine ⟨hszR, by simp [hszW], hsz1, hsz2, hsz3,
        ⟨fun _ _ => id, fun r' hr' hm => getD_set!_bool_mono _ r r' (by omega) hm,
         fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ => rfl, id, id, id⟩⟩
  | vmov dst src =>
      simp only [symStepVecU64, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨hszR, hszW, hsz1, hsz2, hsz3,
        ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, id, id, id, id⟩⟩
  | vzero dst =>
      simp only [symStepVecU64, Option.some.injEq] at h; subst h
      exact ⟨hszR, hszW, hsz1, hsz2, hsz3,
        ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, id, id, id, id⟩⟩
  | vbin op dst src =>
      simp only [symStepVecU64, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h
      exact ⟨hszR, hszW, hsz1, hsz2, hsz3,
        ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id, id, id, id, id⟩⟩
  | _ => simp [symStepVecU64] at h

private theorem foldlM_symStepVecU64_mono {L : LayoutU64} {vs : List (VecInst VReg)} {st st' : SymVecU64}
    (hszR : st.dstReadRows.size = L.dstRows.size)
    (hszW : st.dstWriteRows.size = L.dstRows.size)
    (hsz1 : st.srcReadMask.size = L.srcCount)
    (hsz2 : st.src2ReadMask.size = L.src2Count)
    (hsz3 : st.src3ReadMask.size = L.src3Count)
    (h : vs.foldlM (symStepVecU64 L) st = some st') :
    st'.dstReadRows.size = L.dstRows.size ∧
    st'.dstWriteRows.size = L.dstRows.size ∧
    st'.srcReadMask.size = L.srcCount ∧
    st'.src2ReadMask.size = L.src2Count ∧
    st'.src3ReadMask.size = L.src3Count ∧
    VecMonoU64 L st st' := by
  induction vs generalizing st with
  | nil =>
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h
      exact ⟨hszR, hszW, hsz1, hsz2, hsz3, VecMonoU64.refl L st⟩
  | cons v rest ih =>
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨st1, h1, hr⟩ := h
      obtain ⟨a1, a2, a3, a4, a5, m1⟩ := symStepVecU64_mono hszR hszW hsz1 hsz2 hsz3 h1
      obtain ⟨b1, b2, b3, b4, b5, m2⟩ := ih a1 a2 a3 a4 a5 hr
      exact ⟨b1, b2, b3, b4, b5, m1.trans m2⟩

structure VecInvU64 (L : LayoutU64) (mem₀ : Memory) (dstP srcP src2P src3P : Word)
    (dagBase : LaneDagU64) (st : SymVecU64) (xmms : X86.Xmms) (mem : Memory) : Prop where
  dagWf : DagWfU64 st.dag
  dagExt : DagExtU64 dagBase st.dag
  xmmsSz : st.xmms.size = 16
  realXmmsSz : xmms.size = 16
  dstMemSz : st.dstMem.size = L.dstRows.size
  srcNodesSz : st.srcNodes.size = L.srcCount
  src2NodesSz : st.src2Nodes.size = L.src2Count
  src3NodesSz : st.src3Nodes.size = L.src3Count
  dstReadSz : st.dstReadRows.size = L.dstRows.size
  dstWriteSz : st.dstWriteRows.size = L.dstRows.size
  srcReadSz : st.srcReadMask.size = L.srcCount
  src2ReadSz : st.src2ReadMask.size = L.src2Count
  src3ReadSz : st.src3ReadMask.size = L.src3Count
  perms : mem.readable = mem₀.readable ∧ mem.writable = mem₀.writable
  srcNodesVal : ∀ k (hk : k < L.srcCount),
    st.srcNodes[k]'(by omega) < st.dag.size ∧
    evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.srcNodes[k]'(by omega)) =
      mem₀.read64 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k))
  src2NodesVal : ∀ k (hk : k < L.src2Count),
    st.src2Nodes[k]'(by omega) < st.dag.size ∧
    evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src2Nodes[k]'(by omega)) =
      mem₀.read64 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k))
  src3NodesVal : ∀ k (hk : k < L.src3Count),
    st.src3Nodes[k]'(by omega) < st.dag.size ∧
    evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src3Nodes[k]'(by omega)) =
      mem₀.read64 (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k))
  xmmsVal : ∀ (r : XMM) (row : Row2 Nat), symXmm2Get st.xmms r = some row →
    row.lo < st.dag.size ∧ row.hi < st.dag.size ∧
    xmms.get r = some (Vec128.ofWords
      (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) row.lo)
      (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) row.hi))
  dstMemVal : ∀ r (hr : r < L.dstRows.size) (l : Fin 2),
    (st.dstMem[r]'(by omega)).get l < st.dag.size ∧
    mem.read64 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * l.val)) =
      evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) ((st.dstMem[r]'(by omega)).get l)
  memOutside : ∀ p,
    (∀ r < L.dstRows.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
    mem.bytes p = mem₀.bytes p
  memUnwritten : st.seenDstStore = false → mem = mem₀

private theorem vecInv_extend_dag {L : LayoutU64} {mem₀ mem : Memory} {dstP srcP src2P src3P : Word}
    {dagBase dag' : LaneDagU64} {st : SymVecU64} {xmms : X86.Xmms}
    (hinv : VecInvU64 L mem₀ dstP srcP src2P src3P dagBase st xmms mem)
    (hwf' : DagWfU64 dag') (hext : DagExtU64 st.dag dag') :
    VecInvU64 L mem₀ dstP srcP src2P src3P dagBase { st with dag := dag' } xmms mem :=
  { hinv with
    dagWf := hwf'
    dagExt := hinv.dagExt.trans hext
    srcNodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.srcNodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    src2NodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.src2NodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    src3NodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.src3NodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    xmmsVal := fun r row hg =>
      let ⟨hlo, hhi, hv⟩ := hinv.xmmsVal r row hg
      ⟨Nat.lt_of_lt_of_le hlo hext.le, Nat.lt_of_lt_of_le hhi hext.le, by
        rw [evalDagU64_ext hinv.dagWf hwf' hext _ _ hlo, evalDagU64_ext hinv.dagWf hwf' hext _ _ hhi]; exact hv⟩
    dstMemVal := fun r hr l =>
      let ⟨hlt, hev⟩ := hinv.dstMemVal r hr l
      ⟨Nat.lt_of_lt_of_le hlt hext.le, by rw [evalDagU64_ext hinv.dagWf hwf' hext _ _ hlt]; exact hev⟩ }

private theorem read128_eq_of_read64 {mem : Memory} {a : Word}
    (hperm : Memory.rangeAllowed mem.readable a 16 = true) :
    mem.read128? a = .ok (Vec128.ofWords (mem.read64 a) (mem.read64 (a + 8))) := by
  simp [Memory.read128?, Memory.read128, hperm]

private theorem write128_eq_of_perm {mem : Memory} {a : Word} {v : Vec128}
    (hperm : Memory.rangeAllowed mem.writable a 16 = true) :
    mem.write128? a v = .ok (mem.write128 a v) := by
  simp [Memory.write128?, hperm]

private theorem symStepVecU64_sound {L : LayoutU64} {ρ₀ : Env} {mem₀ mem : Memory}
    {ctx dstP srcP src2P src3P : Word} {dagBase : LaneDagU64}
    {st st' : SymVecU64} {xmms : X86.Xmms} {vi : VecInst VReg}
    (hok : L.ok = true)
    (hdstP : evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hsrc3P : L.src3Count = 0 ∨ evalPrefix ρ₀ ctx L.src3 = some src3P)
    (hdstRPerm : ∀ r < L.dstRows.size, st'.dstReadRows.getD r false = true →
      Memory.rangeAllowed mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true)
    (hdstWPerm : ∀ r < L.dstRows.size, st'.dstWriteRows.getD r false = true →
      Memory.rangeAllowed mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true)
    (hsrcRPerm : ∀ k < L.srcCount, st'.srcReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true)
    (hsrc2RPerm : ∀ k < L.src2Count, st'.src2ReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true)
    (hsrc3RPerm : ∀ k < L.src3Count, st'.src3ReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true)
    (hdisj1 : st'.srcLoadAfterDstStore = true → DstRegionDisjointU64 L dstP srcP L.srcDisp0 L.srcCount)
    (hdisj2 : st'.src2LoadAfterDstStore = true → DstRegionDisjointU64 L dstP src2P L.src2Disp0 L.src2Count)
    (hdisj3 : st'.src3LoadAfterDstStore = true → DstRegionDisjointU64 L dstP src3P L.src3Disp0 L.src3Count)
    (hinv : VecInvU64 L mem₀ dstP srcP src2P src3P dagBase st xmms mem)
    (hstep : symStepVecU64 L st vi = some st') :
    ∃ xmms' mem', VecInst.exec ρ₀ xmms mem ctx vi = some (ρ₀, xmms', mem') ∧
      VecInvU64 L mem₀ dstP srcP src2P src3P dagBase st' xmms' mem' := by
  obtain ⟨hro, _, _, hs1Ok, hs2Ok, hs3Ok⟩ := LayoutU64.ok_props hok
  have hdstMSz := hinv.dstMemSz; have hdstRSz := hinv.dstReadSz; have hdstWSz := hinv.dstWriteSz
  have hsrcNSz := hinv.srcNodesSz; have hsrcRSz := hinv.srcReadSz
  have hsrc2NSz := hinv.src2NodesSz; have hsrc2RSz := hinv.src2ReadSz
  have hsrc3NSz := hinv.src3NodesSz; have hsrc3RSz := hinv.src3ReadSz
  cases vi with
  | vload128 dst src =>
      simp only [symStepVecU64] at hstep
      cases h1 : L.lookupDstRow src with
      | some r =>
          rw [h1] at hstep
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨row, hrow, rfl⟩ := hstep
          obtain ⟨hb, hi, hrlt, hd⟩ := lookupDstRowU64_spec h1
          have hrowEq : row = st.dstMem[r]'(by omega) := by
            rw [Array.getElem?_eq_getElem (by omega : r < st.dstMem.size)] at hrow
            injection hrow with hrow; exact hrow.symm
          subst hrowEq
          have ha : evalAmode ρ₀ ctx src = some (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) := by
            rw [amode_eq_prefix_amode hb hi, hd]; exact evalAmode_prefix_amode hdstP _
          have hperm := hdstRPerm r hrlt (array_getD_set!_self _ r true false (by omega))
          rw [← hinv.perms.1] at hperm
          obtain ⟨hloLt, hloEv⟩ := hinv.dstMemVal r hrlt ⟨0, by decide⟩
          obtain ⟨hhiLt, hhiEv⟩ := hinv.dstMemVal r hrlt ⟨1, by decide⟩
          have hread : mem.read128? (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) =
              .ok (Vec128.ofWords
                (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.dstMem[r]'(by omega)).lo)
                (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.dstMem[r]'(by omega)).hi)) := by
            have h0 : mem.read64 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) =
                evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.dstMem[r]'(by omega)).lo := by
              simpa [Row2.get] using hloEv
            have h8 : mem.read64 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + 8) =
                evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.dstMem[r]'(by omega)).hi := by
              simpa [Row2.get] using hhiEv
            rw [read128_eq_of_read64 hperm, h0, h8]
          refine ⟨xmms.set dst (some (Vec128.ofWords
            (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.dstMem[r]'(by omega)).lo)
            (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.dstMem[r]'(by omega)).hi))),
            mem, by simp only [VecInst.exec, ha, Option.bind_eq_bind, Option.bind_some, hread]; rfl, { hinv with
            xmmsSz := by simp [symXmm2Set, hinv.xmmsSz]
            realXmmsSz := by rw [xmms_set_size]; exact hinv.realXmmsSz
            dstReadSz := by simp [hinv.dstReadSz]
            xmmsVal := fun r' row' hg => by
              by_cases hrr : dst = r'
              · subst hrr
                rw [symXmm2Get_set_self _ hinv.xmmsSz] at hg; injection hg with hg; subst hg
                rw [xmms_get_set_self _ hinv.realXmmsSz]
                exact ⟨hloLt, hhiLt, rfl⟩
              · rw [symXmm2Get_set_ne _ hinv.xmmsSz hrr] at hg
                rw [xmms_get_set_ne _ hinv.realXmmsSz hrr]
                exact hinv.xmmsVal r' row' hg }⟩
      | none =>
          rw [h1] at hstep
          cases h2 : L.lookupSrcRow src with
          | some k =>
              rw [h2] at hstep
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
              obtain ⟨row, hrow, rfl⟩ := hstep
              obtain ⟨hcnt, hb, hi, hk2, hdisp⟩ := lookupWindowRow_spec h2
              have hsrcProps := (LayoutU64.srcRegionOk_props hs1Ok).resolve_left hcnt
              have hrowEq : row = ⟨st.srcNodes[k]'(by omega), st.srcNodes[k + 1]'(by omega)⟩ := by
                unfold readNodes2? at hrow
                rw [dite_eq_left (by omega : k + 2 ≤ st.srcNodes.size)] at hrow
                injection hrow with hrow; exact hrow.symm
              subst hrowEq
              have hse : X86.signExtend32 src.disp.toUInt32 =
                  X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k) :=
                signExtend32_add_nat_gen (by omega) hdisp
              have ha : evalAmode ρ₀ ctx src = some (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) := by
                rw [amode_eq_prefix_amode hb hi, evalAmode_prefix_amode (hsrcP.resolve_left hcnt), hse, UInt64.add_assoc]
              have hperm0 := hsrcRPerm k (by omega) (by
                unfold markRange2
                rw [array_getD_set!_ne _ (k + 1) k true false (by omega)]
                exact array_getD_set!_self _ k true false (by omega))
              have hperm1 := hsrcRPerm (k + 1) (by omega) (by
                unfold markRange2
                exact array_getD_set!_self _ (k + 1) true false (by simp; omega))
              have ha8 : srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k) + 8 =
                  srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * (k + 1)) := by
                rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add,
                    show 8 * k + 8 = 8 * (k + 1) by omega]
              have hperm16 : Memory.rangeAllowed mem.readable
                  (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) 16 = true := by
                rw [hinv.perms.1]; exact rangeAllowed_16_of_2x8 hperm0 (by rw [ha8]; exact hperm1)
              obtain ⟨hloLt, hloEv⟩ := hinv.srcNodesVal k (by omega)
              obtain ⟨hhiLt, hhiEv⟩ := hinv.srcNodesVal (k + 1) (by omega)
              have hr0 : mem.read64 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) =
                  mem₀.read64 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) := by
                cases hsw : st.seenDstStore with
                | false => rw [hinv.memUnwritten hsw]
                | true => exact read64_of_mem_eq_mem0 (by omega) (hdisj1 (by simp [hsw])) hinv.memOutside
              have hr1 : mem.read64 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * (k + 1))) =
                  mem₀.read64 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * (k + 1))) := by
                cases hsw : st.seenDstStore with
                | false => rw [hinv.memUnwritten hsw]
                | true => exact read64_of_mem_eq_mem0 (by omega) (hdisj1 (by simp [hsw])) hinv.memOutside
              have hread : mem.read128? (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) =
                  .ok (Vec128.ofWords
                    (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.srcNodes[k]'(by omega)))
                    (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.srcNodes[k + 1]'(by omega)))) := by
                rw [read128_eq_of_read64 hperm16, ha8, hr0, hr1, hloEv, hhiEv]
              refine ⟨xmms.set dst (some (Vec128.ofWords
                (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.srcNodes[k]'(by omega)))
                (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.srcNodes[k + 1]'(by omega))))),
                mem, by simp only [VecInst.exec, ha, Option.bind_eq_bind, Option.bind_some, hread]; rfl, { hinv with
                xmmsSz := by simp [symXmm2Set, hinv.xmmsSz]
                realXmmsSz := by rw [xmms_set_size]; exact hinv.realXmmsSz
                srcReadSz := by simp [markRange2, hinv.srcReadSz]
                xmmsVal := fun r' row' hg => by
                  by_cases hrr : dst = r'
                  · subst hrr
                    rw [symXmm2Get_set_self _ hinv.xmmsSz] at hg; injection hg with hg; subst hg
                    rw [xmms_get_set_self _ hinv.realXmmsSz]
                    exact ⟨hloLt, hhiLt, rfl⟩
                  · rw [symXmm2Get_set_ne _ hinv.xmmsSz hrr] at hg
                    rw [xmms_get_set_ne _ hinv.realXmmsSz hrr]
                    exact hinv.xmmsVal r' row' hg }⟩
          | none =>
              rw [h2] at hstep
              cases h3 : L.lookupSrc2Row src with
              | some k =>
                  rw [h3] at hstep
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
                  obtain ⟨row, hrow, rfl⟩ := hstep
                  obtain ⟨hcnt, hb, hi, hk2, hdisp⟩ := lookupWindowRow_spec h3
                  have hsrc2Props := (LayoutU64.srcRegionOk_props hs2Ok).resolve_left hcnt
                  have hrowEq : row = ⟨st.src2Nodes[k]'(by omega), st.src2Nodes[k + 1]'(by omega)⟩ := by
                    unfold readNodes2? at hrow
                    rw [dite_eq_left (by omega : k + 2 ≤ st.src2Nodes.size)] at hrow
                    injection hrow with hrow; exact hrow.symm
                  subst hrowEq
                  have hse : X86.signExtend32 src.disp.toUInt32 =
                      X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k) :=
                    signExtend32_add_nat_gen (by omega) hdisp
                  have ha : evalAmode ρ₀ ctx src = some (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) := by
                    rw [amode_eq_prefix_amode hb hi, evalAmode_prefix_amode (hsrc2P.resolve_left hcnt), hse, UInt64.add_assoc]
                  have hperm0 := hsrc2RPerm k (by omega) (by
                    unfold markRange2
                    rw [array_getD_set!_ne _ (k + 1) k true false (by omega)]
                    exact array_getD_set!_self _ k true false (by omega))
                  have hperm1 := hsrc2RPerm (k + 1) (by omega) (by
                    unfold markRange2
                    exact array_getD_set!_self _ (k + 1) true false (by simp; omega))
                  have ha8 : src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k) + 8 =
                      src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * (k + 1)) := by
                    rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add,
                        show 8 * k + 8 = 8 * (k + 1) by omega]
                  have hperm16 : Memory.rangeAllowed mem.readable
                      (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) 16 = true := by
                    rw [hinv.perms.1]; exact rangeAllowed_16_of_2x8 hperm0 (by rw [ha8]; exact hperm1)
                  obtain ⟨hloLt, hloEv⟩ := hinv.src2NodesVal k (by omega)
                  obtain ⟨hhiLt, hhiEv⟩ := hinv.src2NodesVal (k + 1) (by omega)
                  have hr0 : mem.read64 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) =
                      mem₀.read64 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) := by
                    cases hsw : st.seenDstStore with
                    | false => rw [hinv.memUnwritten hsw]
                    | true => exact read64_of_mem_eq_mem0 (by omega) (hdisj2 (by simp [hsw])) hinv.memOutside
                  have hr1 : mem.read64 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * (k + 1))) =
                      mem₀.read64 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * (k + 1))) := by
                    cases hsw : st.seenDstStore with
                    | false => rw [hinv.memUnwritten hsw]
                    | true => exact read64_of_mem_eq_mem0 (by omega) (hdisj2 (by simp [hsw])) hinv.memOutside
                  have hread : mem.read128? (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) =
                      .ok (Vec128.ofWords
                        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src2Nodes[k]'(by omega)))
                        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src2Nodes[k + 1]'(by omega)))) := by
                    rw [read128_eq_of_read64 hperm16, ha8, hr0, hr1, hloEv, hhiEv]
                  refine ⟨xmms.set dst (some (Vec128.ofWords
                    (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src2Nodes[k]'(by omega)))
                    (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src2Nodes[k + 1]'(by omega))))),
                    mem, by simp only [VecInst.exec, ha, Option.bind_eq_bind, Option.bind_some, hread]; rfl, { hinv with
                    xmmsSz := by simp [symXmm2Set, hinv.xmmsSz]
                    realXmmsSz := by rw [xmms_set_size]; exact hinv.realXmmsSz
                    src2ReadSz := by simp [markRange2, hinv.src2ReadSz]
                    xmmsVal := fun r' row' hg => by
                      by_cases hrr : dst = r'
                      · subst hrr
                        rw [symXmm2Get_set_self _ hinv.xmmsSz] at hg; injection hg with hg; subst hg
                        rw [xmms_get_set_self _ hinv.realXmmsSz]
                        exact ⟨hloLt, hhiLt, rfl⟩
                      · rw [symXmm2Get_set_ne _ hinv.xmmsSz hrr] at hg
                        rw [xmms_get_set_ne _ hinv.realXmmsSz hrr]
                        exact hinv.xmmsVal r' row' hg }⟩
              | none =>
                  rw [h3] at hstep
                  cases h4 : L.lookupSrc3Row src with
                  | some k =>
                      rw [h4] at hstep
                      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
                      obtain ⟨row, hrow, rfl⟩ := hstep
                      obtain ⟨hcnt, hb, hi, hk2, hdisp⟩ := lookupWindowRow_spec h4
                      have hsrc3Props := (LayoutU64.srcRegionOk_props hs3Ok).resolve_left hcnt
                      have hrowEq : row = ⟨st.src3Nodes[k]'(by omega), st.src3Nodes[k + 1]'(by omega)⟩ := by
                        unfold readNodes2? at hrow
                        rw [dite_eq_left (by omega : k + 2 ≤ st.src3Nodes.size)] at hrow
                        injection hrow with hrow; exact hrow.symm
                      subst hrowEq
                      have hse : X86.signExtend32 src.disp.toUInt32 =
                          X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k) :=
                        signExtend32_add_nat_gen (by omega) hdisp
                      have ha : evalAmode ρ₀ ctx src = some (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) := by
                        rw [amode_eq_prefix_amode hb hi, evalAmode_prefix_amode (hsrc3P.resolve_left hcnt), hse, UInt64.add_assoc]
                      have hperm0 := hsrc3RPerm k (by omega) (by
                        unfold markRange2
                        rw [array_getD_set!_ne _ (k + 1) k true false (by omega)]
                        exact array_getD_set!_self _ k true false (by omega))
                      have hperm1 := hsrc3RPerm (k + 1) (by omega) (by
                        unfold markRange2
                        exact array_getD_set!_self _ (k + 1) true false (by simp; omega))
                      have ha8 : src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k) + 8 =
                          src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * (k + 1)) := by
                        rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add,
                            show 8 * k + 8 = 8 * (k + 1) by omega]
                      have hperm16 : Memory.rangeAllowed mem.readable
                          (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) 16 = true := by
                        rw [hinv.perms.1]; exact rangeAllowed_16_of_2x8 hperm0 (by rw [ha8]; exact hperm1)
                      obtain ⟨hloLt, hloEv⟩ := hinv.src3NodesVal k (by omega)
                      obtain ⟨hhiLt, hhiEv⟩ := hinv.src3NodesVal (k + 1) (by omega)
                      have hr0 : mem.read64 (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) =
                          mem₀.read64 (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) := by
                        cases hsw : st.seenDstStore with
                        | false => rw [hinv.memUnwritten hsw]
                        | true => exact read64_of_mem_eq_mem0 (by omega) (hdisj3 (by simp [hsw])) hinv.memOutside
                      have hr1 : mem.read64 (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * (k + 1))) =
                          mem₀.read64 (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * (k + 1))) := by
                        cases hsw : st.seenDstStore with
                        | false => rw [hinv.memUnwritten hsw]
                        | true => exact read64_of_mem_eq_mem0 (by omega) (hdisj3 (by simp [hsw])) hinv.memOutside
                      have hread : mem.read128? (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) =
                          .ok (Vec128.ofWords
                            (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src3Nodes[k]'(by omega)))
                            (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src3Nodes[k + 1]'(by omega)))) := by
                        rw [read128_eq_of_read64 hperm16, ha8, hr0, hr1, hloEv, hhiEv]
                      refine ⟨xmms.set dst (some (Vec128.ofWords
                        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src3Nodes[k]'(by omega)))
                        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.src3Nodes[k + 1]'(by omega))))),
                        mem, by simp only [VecInst.exec, ha, Option.bind_eq_bind, Option.bind_some, hread]; rfl, { hinv with
                        xmmsSz := by simp [symXmm2Set, hinv.xmmsSz]
                        realXmmsSz := by rw [xmms_set_size]; exact hinv.realXmmsSz
                        src3ReadSz := by simp [markRange2, hinv.src3ReadSz]
                        xmmsVal := fun r' row' hg => by
                          by_cases hrr : dst = r'
                          · subst hrr
                            rw [symXmm2Get_set_self _ hinv.xmmsSz] at hg; injection hg with hg; subst hg
                            rw [xmms_get_set_self _ hinv.realXmmsSz]
                            exact ⟨hloLt, hhiLt, rfl⟩
                          · rw [symXmm2Get_set_ne _ hinv.xmmsSz hrr] at hg
                            rw [xmms_get_set_ne _ hinv.realXmmsSz hrr]
                            exact hinv.xmmsVal r' row' hg }⟩
                  | none => rw [h4] at hstep; cases hstep
  | vstore128 dst src =>
      simp only [symStepVecU64, guard, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
      obtain ⟨_, _, r, hlr, row, hxs, rfl⟩ := hstep
      obtain ⟨hb, hi, hrlt, hd⟩ := lookupDstRowU64_spec hlr
      have ha : evalAmode ρ₀ ctx dst = some (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) := by
        rw [amode_eq_prefix_amode hb hi, hd]; exact evalAmode_prefix_amode hdstP _
      obtain ⟨hloLt, hhiLt, hxv⟩ := hinv.xmmsVal src row hxs
      have hperm := hdstWPerm r hrlt (array_getD_set!_self _ r true false (by omega))
      rw [← hinv.perms.2] at hperm
      let vRow : Row2 Word := ⟨evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) row.lo,
                               evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) row.hi⟩
      have hw : mem.write128? (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) (Vec128.ofWords vRow.lo vRow.hi) =
          .ok (mem.write128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) (Vec128.ofWords vRow.lo vRow.hi)) :=
        write128_eq_of_perm hperm
      refine ⟨xmms, mem.write128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) (Vec128.ofWords vRow.lo vRow.hi),
        by simp [VecInst.exec, ha, hxv, hw, vRow], { hinv with
          dstMemSz := by simp [hinv.dstMemSz]
          dstWriteSz := by simp [hinv.dstWriteSz]
          perms := ⟨by rw [(write128_perms _ _ _).1]; exact hinv.perms.1,
                    by rw [(write128_perms _ _ _).2]; exact hinv.perms.2⟩
          dstMemVal := fun r' hr' l' => by
            by_cases hrr : r = r'
            · subst hrr
              rw [array_get_set!_self _ _ _ (by omega)]
              refine ⟨by rcases l' with ⟨l', hl'⟩; match l', hl' with | 0, _ => exact hloLt | 1, _ => exact hhiLt, ?_⟩
              rw [write128_read64_lane]
              rcases l' with ⟨l', hl'⟩; match l', hl' with | 0, _ => rfl | 1, _ => rfl
            · rw [array_get_set!_ne _ _ _ _ (by omega) hrr]
              obtain ⟨hlt0, hv0⟩ := hinv.dstMemVal r' hr' l'
              refine ⟨hlt0, ?_⟩
              rw [write128_read64_disjoint]
              · exact hv0
              · intro i hi j hj heq
                rw [UInt64.add_assoc, ← UInt64.ofNat_add] at heq
                exact rowOffsOk_disjoint hro dstP hr' hrlt (Ne.symm hrr) (by have := l'.isLt; omega) hj heq
          memOutside := fun p hp => by
            rw [write128_bytes_other _ _ _ (fun j hj => hp r hrlt j hj)]
            exact hinv.memOutside p hp
          memUnwritten := fun h => by cases h }⟩
  | vmov dst src =>
      simp only [symStepVecU64, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
      obtain ⟨row, hxs, rfl⟩ := hstep
      obtain ⟨hloLt, hhiLt, hxv⟩ := hinv.xmmsVal src row hxs
      refine ⟨xmms.set dst (some (Vec128.ofWords
        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) row.lo)
        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) row.hi))),
        mem, by simp [VecInst.exec, hxv], { hinv with
        xmmsSz := by simp [symXmm2Set, hinv.xmmsSz]
        realXmmsSz := by rw [xmms_set_size]; exact hinv.realXmmsSz
        xmmsVal := fun r' row' hg => by
          by_cases hrr : dst = r'
          · subst hrr
            rw [symXmm2Get_set_self _ hinv.xmmsSz] at hg; injection hg with hg; subst hg
            rw [xmms_get_set_self _ hinv.realXmmsSz]
            exact ⟨hloLt, hhiLt, rfl⟩
          · rw [symXmm2Get_set_ne _ hinv.xmmsSz hrr] at hg
            rw [xmms_get_set_ne _ hinv.realXmmsSz hrr]
            exact hinv.xmmsVal r' row' hg }⟩
  | vzero dst =>
      simp only [symStepVecU64, Option.some.injEq] at hstep; subst hstep
      obtain ⟨hlt, hwf', hext, hev⟩ := mkZero_spec hinv.dagWf (layoutInitU64 L mem₀ dstP srcP src2P src3P)
      have hinv1 := vecInv_extend_dag hinv hwf' hext
      refine ⟨xmms.set dst (some 0), mem, by simp [VecInst.exec], { hinv1 with
        xmmsSz := by simp [symXmm2Set, hinv1.xmmsSz]
        realXmmsSz := by rw [xmms_set_size]; exact hinv1.realXmmsSz
        xmmsVal := fun r' row' hg => by
          by_cases hrr : dst = r'
          · subst hrr
            rw [symXmm2Get_set_self _ hinv1.xmmsSz] at hg; injection hg with hg; subst hg
            rw [xmms_get_set_self _ hinv1.realXmmsSz]
            exact ⟨hlt, hlt, by simp [Row2.replicate, hev, ofWords_zero]⟩
          · rw [symXmm2Get_set_ne _ hinv1.xmmsSz hrr] at hg
            rw [xmms_get_set_ne _ hinv1.realXmmsSz hrr]
            exact hinv1.xmmsVal r' row' hg }⟩
  | vbin op dst src =>
      simp only [symStepVecU64, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
      obtain ⟨bop, hop, a, hxa, b, hxb, rfl⟩ := hstep
      obtain ⟨haLo, haHi, hxvA⟩ := hinv.xmmsVal dst a hxa
      obtain ⟨hbLo, hbHi, hxvB⟩ := hinv.xmmsVal src b hxb
      obtain ⟨hlo1, hwf1, hext1, hevLo⟩ := mkBin_spec hinv.dagWf bop haLo hbLo (layoutInitU64 L mem₀ dstP srcP src2P src3P)
      have haHi1 : a.hi < (st.dag.mkBin bop a.lo b.lo).2.size := Nat.lt_of_lt_of_le haHi hext1.le
      have hbHi1 : b.hi < (st.dag.mkBin bop a.lo b.lo).2.size := Nat.lt_of_lt_of_le hbHi hext1.le
      obtain ⟨hhi2, hwf2, hext2, hevHi⟩ := mkBin_spec hwf1 bop haHi1 hbHi1 (layoutInitU64 L mem₀ dstP srcP src2P src3P)
      have hext12 : DagExtU64 st.dag ((st.dag.mkBin bop a.lo b.lo).2.mkBin bop a.hi b.hi).2 := hext1.trans hext2
      have hinv2 := vecInv_extend_dag hinv hwf2 hext12
      have hlo2 : (st.dag.mkBin bop a.lo b.lo).1 < ((st.dag.mkBin bop a.lo b.lo).2.mkBin bop a.hi b.hi).2.size :=
        Nat.lt_of_lt_of_le hlo1 hext2.le
      have hloEval2 : evalDagU64 ((st.dag.mkBin bop a.lo b.lo).2.mkBin bop a.hi b.hi).2
          (layoutInitU64 L mem₀ dstP srcP src2P src3P) (st.dag.mkBin bop a.lo b.lo).1 =
          bop.eval (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) a.lo)
                   (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) b.lo) := by
        rw [evalDagU64_ext hwf1 hwf2 hext2 _ _ hlo1, hevLo]
      have hhiEval2 : evalDagU64 ((st.dag.mkBin bop a.lo b.lo).2.mkBin bop a.hi b.hi).2
          (layoutInitU64 L mem₀ dstP srcP src2P src3P) ((st.dag.mkBin bop a.lo b.lo).2.mkBin bop a.hi b.hi).1 =
          bop.eval (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) a.hi)
                   (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) b.hi) := by
        rw [hevHi, evalDagU64_ext hinv.dagWf hwf1 hext1 _ _ haHi, evalDagU64_ext hinv.dagWf hwf1 hext1 _ _ hbHi]
      have happ := vecBinOp_ofWords hop
        ⟨evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) a.lo,
         evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) a.hi⟩
        ⟨evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) b.lo,
         evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) b.hi⟩
      let vA := Vec128.ofWords
        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) a.lo)
        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) a.hi)
      let vB := Vec128.ofWords
        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) b.lo)
        (evalDagU64 st.dag (layoutInitU64 L mem₀ dstP srcP src2P src3P) b.hi)
      refine ⟨xmms.set dst (some (op.apply vA vB)), mem, by simp [VecInst.exec, hxvA, hxvB, vA, vB], { hinv2 with
        xmmsSz := by simp [symXmm2Set, hinv2.xmmsSz]
        realXmmsSz := by rw [xmms_set_size]; exact hinv2.realXmmsSz
        xmmsVal := fun r' row' hg => by
          by_cases hrr : dst = r'
          · subst hrr
            rw [symXmm2Get_set_self _ hinv2.xmmsSz] at hg; injection hg with hg; subst hg
            rw [xmms_get_set_self _ hinv2.realXmmsSz]
            exact ⟨hlo2, hhi2, by simpa [applyBinRow2, hloEval2, hhiEval2, vA, vB] using happ⟩
          · rw [symXmm2Get_set_ne _ hinv2.xmmsSz hrr] at hg
            rw [xmms_get_set_ne _ hinv2.realXmmsSz hrr]
            exact hinv2.xmmsVal r' row' hg }⟩
  | _ => simp [symStepVecU64] at hstep

private theorem foldlM_symStepVecU64_sound {L : LayoutU64} {ρ₀ : Env} {mem₀ : Memory}
    {ctx dstP srcP src2P src3P : Word} {dagBase : LaneDagU64}
    {vs : List (VecInst VReg)} {st stFinal : SymVecU64} {xmms : X86.Xmms} {mem : Memory}
    (hok : L.ok = true)
    (hdstP : evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hsrc3P : L.src3Count = 0 ∨ evalPrefix ρ₀ ctx L.src3 = some src3P)
    (hdstRPerm : ∀ r < L.dstRows.size, stFinal.dstReadRows.getD r false = true →
      Memory.rangeAllowed mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true)
    (hdstWPerm : ∀ r < L.dstRows.size, stFinal.dstWriteRows.getD r false = true →
      Memory.rangeAllowed mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true)
    (hsrcRPerm : ∀ k < L.srcCount, stFinal.srcReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true)
    (hsrc2RPerm : ∀ k < L.src2Count, stFinal.src2ReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true)
    (hsrc3RPerm : ∀ k < L.src3Count, stFinal.src3ReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true)
    (hdisj1 : stFinal.srcLoadAfterDstStore = true → DstRegionDisjointU64 L dstP srcP L.srcDisp0 L.srcCount)
    (hdisj2 : stFinal.src2LoadAfterDstStore = true → DstRegionDisjointU64 L dstP src2P L.src2Disp0 L.src2Count)
    (hdisj3 : stFinal.src3LoadAfterDstStore = true → DstRegionDisjointU64 L dstP src3P L.src3Disp0 L.src3Count)
    (hinv : VecInvU64 L mem₀ dstP srcP src2P src3P dagBase st xmms mem)
    (hfold : vs.foldlM (symStepVecU64 L) st = some stFinal) :
    ∃ xmms' mem', execVecSeq ρ₀ xmms mem ctx vs = some (ρ₀, xmms', mem') ∧
      VecInvU64 L mem₀ dstP srcP src2P src3P dagBase stFinal xmms' mem' := by
  induction vs generalizing st xmms mem with
  | nil =>
      simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold; subst hfold
      exact ⟨xmms, mem, rfl, hinv⟩
  | cons v rest ih =>
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hfold
      obtain ⟨st1, hstep, hrest⟩ := hfold
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := symStepVecU64_mono hinv.dstReadSz hinv.dstWriteSz hinv.srcReadSz hinv.src2ReadSz hinv.src3ReadSz hstep
      obtain ⟨_, _, _, _, _, hmono⟩ := foldlM_symStepVecU64_mono a1 a2 a3 a4 a5 hrest
      obtain ⟨xmms1, mem1, hex1, hinv1⟩ := symStepVecU64_sound hok hdstP hsrcP hsrc2P hsrc3P
        (fun r hr hm => hdstRPerm r hr (hmono.dstRead r hr hm))
        (fun r hr hm => hdstWPerm r hr (hmono.dstWrite r hr hm))
        (fun k hk hm => hsrcRPerm k hk (hmono.srcRead k hk hm))
        (fun k hk hm => hsrc2RPerm k hk (hmono.src2Read k hk hm))
        (fun k hk hm => hsrc3RPerm k hk (hmono.src3Read k hk hm))
        (fun h => hdisj1 (hmono.srcAfter h))
        (fun h => hdisj2 (hmono.src2After h))
        (fun h => hdisj3 (hmono.src3After h))
        hinv hstep
      obtain ⟨xmms', mem', hexRest, hinvFinal⟩ := ih hinv1 hrest
      exact ⟨xmms', mem', by simp [execVecSeq, hex1, hexRest], hinvFinal⟩

private theorem memory_eq_of_u64_rows {L : LayoutU64} {m1 m2 mem₀ : Memory} {dstP : Word}
    (hp1 : m1.readable = mem₀.readable ∧ m1.writable = mem₀.writable)
    (hp2 : m2.readable = mem₀.readable ∧ m2.writable = mem₀.writable)
    (hout1 : ∀ p, (∀ r < L.dstRows.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
      m1.bytes p = mem₀.bytes p)
    (hout2 : ∀ p, (∀ r < L.dstRows.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
      m2.bytes p = mem₀.bytes p)
    (hrows : ∀ r < L.dstRows.size, ∀ l : Fin 2,
      m1.read64 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * l.val)) =
      m2.read64 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (8 * l.val))) :
    m1 = m2 := by
  cases m1 with | mk b1 r1 w1 =>
  cases m2 with | mk b2 r2 w2 =>
  simp only at hp1 hp2
  have hr : r1 = r2 := hp1.1.trans hp2.1.symm
  have hw : w1 = w2 := hp1.2.trans hp2.2.symm
  subst hr; subst hw
  congr 1; funext p
  by_cases hin : ∃ r < L.dstRows.size, ∃ b < 16, p = dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b
  · obtain ⟨r, hr, b, hb, rfl⟩ := hin
    have hl : b / 8 < 2 := by omega
    have hbyte := read64_bytes_eq (hrows r hr ⟨b / 8, hl⟩) (b % 8) (by omega)
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, show 8 * (b / 8) + b % 8 = b by omega] at hbyte
    exact hbyte
  · have hout : ∀ r < L.dstRows.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b :=
      fun r hr b hb heq => hin ⟨r, hr, b, hb, heq⟩
    exact (hout1 p hout).trans (hout2 p hout).symm

/-- **Main slice-level soundness theorem for `RegSimdU64`**:
If `validateU64Slice L slice vec dead = some g` and the scalar slice executes from `(ρ₀, mem₀)` to
`(ρ', mem')`, then whenever all source windows flagged in `g` are disjoint from `dst`:
1. The vectorized `vec` sequence succeeds from `(ρ₀, xmms₀, mem₀)` and produces **identical** final
   memory `mem'` and identical values on every non-dead GPR (`r ∉ dead`).
2. `L.dst` and every active source prefix (`src`, `src2`, `src3`) are defined in `ρ₀`. -/
theorem validateU64Slice_sound {L : LayoutU64} {slice : List (Inst VReg)} {vec : List (VecInst VReg)}
    {dead : List VReg} {g : GuardFlags} {ρ₀ ρ' : Env} {xmms₀ : X86.Xmms}
    {mem₀ mem' : Memory} {ctx : Word}
    (hxmSz : xmms₀.size = 16)
    (hval : validateU64Slice L slice vec dead = some g)
    (hexec : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem'))
    (hdisj : ∀ dstP, evalPrefix ρ₀ ctx L.dst = some dstP →
      (g.needSrc = true → ∀ srcP, evalPrefix ρ₀ ctx L.src = some srcP →
        DstRegionDisjointU64 L dstP srcP L.srcDisp0 L.srcCount) ∧
      (g.needSrc2 = true → ∀ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P →
        DstRegionDisjointU64 L dstP src2P L.src2Disp0 L.src2Count) ∧
      (g.needSrc3 = true → ∀ src3P, evalPrefix ρ₀ ctx L.src3 = some src3P →
        DstRegionDisjointU64 L dstP src3P L.src3Disp0 L.src3Count)) :
    ∃ xmms', execVecSeq ρ₀ xmms₀ mem₀ ctx vec = some (ρ₀, xmms', mem') ∧
      xmms'.size = 16 ∧
      (∀ r, r ∉ dead → ρ'[r]? = ρ₀[r]?) := by
  unfold validateU64Slice at hval
  simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hval
  obtain ⟨_, hok, _, hdstS, _, hsrcS, _, hsrc2S, _, hsrc3S, _, hdead, _, _, sc, hsc,
          vc, hvc, _, hdstT, _, hsrcT, _, hsrc2T, _, hsrc3T, _, hrowsOk, _, hs1Ok, _, hs2Ok, _, hs3Ok, hg⟩ := hval
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not] at hok hdstS hsrcS hsrc2S hsrc3S hdead hdstT hsrcT hsrc2T hsrc3T hrowsOk hs1Ok hs2Ok hs3Ok
  have hdstT' : ∃ r < L.dstRows.size,
      (sc.dstReadMask.getD r (Row2.replicate false)).lo = true ∨
      (sc.dstReadMask.getD r (Row2.replicate false)).hi = true ∨
      (sc.dstWriteMask.getD r (Row2.replicate false)).lo = true ∨
      (sc.dstWriteMask.getD r (Row2.replicate false)).hi = true := by
    obtain ⟨r, hr, hb⟩ := List.any_eq_true.1 hdstT
    rw [List.mem_range] at hr
    simp only [Bool.or_eq_true] at hb
    rcases hb with ((h | h) | h) | h
    · exact ⟨r, hr, .inl h⟩
    · exact ⟨r, hr, .inr (.inl h)⟩
    · exact ⟨r, hr, .inr (.inr (.inl h))⟩
    · exact ⟨r, hr, .inr (.inr (.inr h))⟩
  have hsrcT' : L.srcCount = 0 ∨ ∃ k < L.srcCount, sc.srcReadMask.getD k false = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrcT
    rcases hsrcT with h0 | ha
    · exact .inl h0
    · obtain ⟨k, hk, hb⟩ := List.any_eq_true.1 ha
      exact .inr ⟨k, List.mem_range.1 hk, hb⟩
  have hsrc2T' : L.src2Count = 0 ∨ ∃ k < L.src2Count, sc.src2ReadMask.getD k false = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrc2T
    rcases hsrc2T with h0 | ha
    · exact .inl h0
    · obtain ⟨k, hk, hb⟩ := List.any_eq_true.1 ha
      exact .inr ⟨k, List.mem_range.1 hk, hb⟩
  have hsrc3T' : L.src3Count = 0 ∨ ∃ k < L.src3Count, sc.src3ReadMask.getD k false = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrc3T
    rcases hsrc3T with h0 | ha
    · exact .inl h0
    · obtain ⟨k, hk, hb⟩ := List.any_eq_true.1 ha
      exact .inr ⟨k, List.mem_range.1 hk, hb⟩
  obtain ⟨⟨dstP, hdstP⟩, hsrcPE, hsrc2PE, hsrc3PE⟩ :=
    prefixes_defined_of_scalar_u64 hdstS hsrcS hsrc2S hsrc3S hdstT' hsrcT' hsrc2T' hsrc3T' hsc hexec
  let srcP : Word := match evalPrefix ρ₀ ctx L.src with | some w => w | none => 0
  let src2P : Word := match evalPrefix ρ₀ ctx L.src2 with | some w => w | none => 0
  let src3P : Word := match evalPrefix ρ₀ ctx L.src3 with | some w => w | none => 0
  have hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP :=
    hsrcPE.elim .inl (fun ⟨w, hw⟩ => .inr (by simp [srcP, hw]))
  have hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P :=
    hsrc2PE.elim .inl (fun ⟨w, hw⟩ => .inr (by simp [src2P, hw]))
  have hsrc3P : L.src3Count = 0 ∨ evalPrefix ρ₀ ctx L.src3 = some src3P :=
    hsrc3PE.elim .inl (fun ⟨w, hw⟩ => .inr (by simp [src3P, hw]))
  obtain ⟨hd1, hd2, hd3⟩ := hdisj dstP hdstP
  have hdisjSc1 : sc.srcReadAfterDstWrite = true → DstRegionDisjointU64 L dstP srcP L.srcDisp0 L.srcCount := by
    intro h
    by_cases h0 : L.srcCount = 0
    · intro _ _ _ _ k hk; omega
    · have hg1 : g.needSrc = true := by rw [← hg]; simp [bne_iff_ne, h0, h]
      exact hd1 hg1 srcP (hsrcP.resolve_left h0)
  have hdisjSc2 : sc.src2ReadAfterDstWrite = true → DstRegionDisjointU64 L dstP src2P L.src2Disp0 L.src2Count := by
    intro h
    by_cases h0 : L.src2Count = 0
    · intro _ _ _ _ k hk; omega
    · have hg2 : g.needSrc2 = true := by rw [← hg]; simp [bne_iff_ne, h0, h]
      exact hd2 hg2 src2P (hsrc2P.resolve_left h0)
  have hdisjSc3 : sc.src3ReadAfterDstWrite = true → DstRegionDisjointU64 L dstP src3P L.src3Disp0 L.src3Count := by
    intro h
    by_cases h0 : L.src3Count = 0
    · intro _ _ _ _ k hk; omega
    · have hg3 : g.needSrc3 = true := by rw [← hg]; simp [bne_iff_ne, h0, h]
      exact hd3 hg3 src3P (hsrc3P.resolve_left h0)
  have hscInv := symExecScalarU64_sound hok hdead hdstS hsrcS hsrc2S hsrc3S
    hdstP hsrcP hsrc2P hsrc3P hdisjSc1 hdisjSc2 hdisjSc3 hsc hexec
  have hdisjVc1 : vc.srcLoadAfterDstStore = true → DstRegionDisjointU64 L dstP srcP L.srcDisp0 L.srcCount := by
    intro h
    by_cases h0 : L.srcCount = 0
    · intro _ _ _ _ k hk; omega
    · have hg1 : g.needSrc = true := by rw [← hg]; simp [bne_iff_ne, h0, h]
      exact hd1 hg1 srcP (hsrcP.resolve_left h0)
  have hdisjVc2 : vc.src2LoadAfterDstStore = true → DstRegionDisjointU64 L dstP src2P L.src2Disp0 L.src2Count := by
    intro h
    by_cases h0 : L.src2Count = 0
    · intro _ _ _ _ k hk; omega
    · have hg2 : g.needSrc2 = true := by rw [← hg]; simp [bne_iff_ne, h0, h]
      exact hd2 hg2 src2P (hsrc2P.resolve_left h0)
  have hdisjVc3 : vc.src3LoadAfterDstStore = true → DstRegionDisjointU64 L dstP src3P L.src3Disp0 L.src3Count := by
    intro h
    by_cases h0 : L.src3Count = 0
    · intro _ _ _ _ k hk; omega
    · have hg3 : g.needSrc3 = true := by rw [← hg]; simp [bne_iff_ne, h0, h]
      exact hd3 hg3 src3P (hsrc3P.resolve_left h0)
  obtain ⟨hwf0, _, hdstSz0, hsrcSz0, hsrc2Sz0, hsrc3Sz0, hdstEv0, hsrcEv0, hsrc2Ev0, hsrc3Ev0⟩ :=
    initDagU64_spec L.dstRows.size L.srcCount L.src2Count L.src3Count
      (layoutInitU64 L mem₀ dstP srcP src2P src3P)
  have hvcInv0 : VecInvU64 L mem₀ dstP srcP src2P src3P sc.dag
      { dag := sc.dag
        xmms := Array.replicate 16 none
        dstMem := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).2.1
        srcNodes := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).2.2.1
        src2Nodes := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).2.2.2.1
        src3Nodes := (initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count).2.2.2.2
        dstReadRows := Array.replicate L.dstRows.size false
        dstWriteRows := Array.replicate L.dstRows.size false
        srcReadMask := Array.replicate L.srcCount false
        src2ReadMask := Array.replicate L.src2Count false
        src3ReadMask := Array.replicate L.src3Count false
        seenDstStore := false
        srcLoadAfterDstStore := false
        src2LoadAfterDstStore := false
        src3LoadAfterDstStore := false } xmms₀ mem₀ :=
    { dagWf := hscInv.dagWf
      dagExt := DagExtU64.refl sc.dag
      xmmsSz := by simp
      realXmmsSz := hxmSz
      dstMemSz := hdstSz0
      srcNodesSz := hsrcSz0
      src2NodesSz := hsrc2Sz0
      src3NodesSz := hsrc3Sz0
      dstReadSz := by simp
      dstWriteSz := by simp
      srcReadSz := by simp
      src2ReadSz := by simp
      src3ReadSz := by simp
      perms := ⟨rfl, rfl⟩
      srcNodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrcEv0 k hk
        refine ⟨Nat.lt_of_lt_of_le hlt hscInv.dagExt.le, ?_⟩
        rw [evalDagU64_ext hwf0 hscInv.dagWf hscInv.dagExt _ _ hlt, hev]
        unfold layoutInitU64
        have h1 : ¬ 2 * L.dstRows.size + k < 2 * L.dstRows.size := by omega
        have h2 : 2 * L.dstRows.size + k < 2 * L.dstRows.size + L.srcCount := by omega
        simp [h1, h2]
      src2NodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrc2Ev0 k hk
        refine ⟨Nat.lt_of_lt_of_le hlt hscInv.dagExt.le, ?_⟩
        rw [evalDagU64_ext hwf0 hscInv.dagWf hscInv.dagExt _ _ hlt, hev]
        unfold layoutInitU64
        have h1 : ¬ 2 * L.dstRows.size + L.srcCount + k < 2 * L.dstRows.size := by omega
        have h2 : ¬ 2 * L.dstRows.size + L.srcCount + k < 2 * L.dstRows.size + L.srcCount := by omega
        have h3 : 2 * L.dstRows.size + L.srcCount + k < 2 * L.dstRows.size + L.srcCount + L.src2Count := by omega
        simp [h1, h2, h3]
      src3NodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrc3Ev0 k hk
        refine ⟨Nat.lt_of_lt_of_le hlt hscInv.dagExt.le, ?_⟩
        rw [evalDagU64_ext hwf0 hscInv.dagWf hscInv.dagExt _ _ hlt, hev]
        unfold layoutInitU64
        have h1 : ¬ 2 * L.dstRows.size + L.srcCount + L.src2Count + k < 2 * L.dstRows.size := by omega
        have h2 : ¬ 2 * L.dstRows.size + L.srcCount + L.src2Count + k < 2 * L.dstRows.size + L.srcCount := by omega
        have h3 : ¬ 2 * L.dstRows.size + L.srcCount + L.src2Count + k < 2 * L.dstRows.size + L.srcCount + L.src2Count := by omega
        simp [h1, h2, h3]
      xmmsVal := fun r _ hg => by
        unfold symXmm2Get at hg
        rw [Array.getElem?_eq_getElem (by simp [xmmIndex_lt r])] at hg
        simp at hg
      dstMemVal := fun r hr l => by
        obtain ⟨hlt, hev⟩ := hdstEv0 r hr l
        refine ⟨Nat.lt_of_lt_of_le hlt hscInv.dagExt.le, ?_⟩
        rw [evalDagU64_ext hwf0 hscInv.dagWf hscInv.dagExt _ _ hlt, hev]
        unfold layoutInitU64
        have hl := l.isLt
        have h1 : 2 * r + l.val < 2 * L.dstRows.size := by omega
        simp only [h1, ↓reduceIte, show (2 * r + l.val) / 2 = r by omega, show (2 * r + l.val) % 2 = l.val by omega]
      memOutside := fun _ _ => rfl
      memUnwritten := fun _ => rfl }
  have hscRSz := hscInv.dstReadSz; have hscWSz := hscInv.dstWriteSz
  have hscS1Sz := hscInv.srcReadSz; have hscS2Sz := hscInv.src2ReadSz; have hscS3Sz := hscInv.src3ReadSz
  have hscMemSz := hscInv.dstMemSz
  have hdstRPerm : ∀ r < L.dstRows.size, vc.dstReadRows.getD r false = true →
      Memory.rangeAllowed mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true := by
    intro r hr hvr
    have hrow := List.all_eq_true.1 hrowsOk r (List.mem_range.2 hr)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
    have hall : (sc.dstReadMask.getD r (Row2.replicate false)).allBool = true :=
      hrow.1.1.resolve_left (by simp [hvr])
    simp only [Row2.allBool, Bool.and_eq_true] at hall
    have hlo : (sc.dstReadMask[r]'(by omega)).lo = true := by
      simpa [Array.getD, show r < sc.dstReadMask.size by omega] using hall.1
    have hhi : (sc.dstReadMask[r]'(by omega)).hi = true := by
      simpa [Array.getD, show r < sc.dstReadMask.size by omega] using hall.2
    have hp0 := hscInv.dstReadPerm r hr ⟨0, by decide⟩ hlo
    have hp1 := hscInv.dstReadPerm r hr ⟨1, by decide⟩ hhi
    exact rangeAllowed_16_of_2x8 (by simpa using hp0) (by simpa using hp1)
  have hdstWPerm : ∀ r < L.dstRows.size, vc.dstWriteRows.getD r false = true →
      Memory.rangeAllowed mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true := by
    intro r hr hvw
    have hrow := List.all_eq_true.1 hrowsOk r (List.mem_range.2 hr)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
    have hall : (sc.dstWriteMask.getD r (Row2.replicate false)).allBool = true :=
      hrow.1.2.resolve_left (by simp [hvw])
    simp only [Row2.allBool, Bool.and_eq_true] at hall
    have hlo : (sc.dstWriteMask[r]'(by omega)).lo = true := by
      simpa [Array.getD, show r < sc.dstWriteMask.size by omega] using hall.1
    have hhi : (sc.dstWriteMask[r]'(by omega)).hi = true := by
      simpa [Array.getD, show r < sc.dstWriteMask.size by omega] using hall.2
    have hp0 := hscInv.dstWritePerm r hr ⟨0, by decide⟩ hlo
    have hp1 := hscInv.dstWritePerm r hr ⟨1, by decide⟩ hhi
    exact rangeAllowed_16_of_2x8 (by simpa using hp0) (by simpa using hp1)
  have hsrcRPerm : ∀ k < L.srcCount, vc.srcReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true := by
    intro k hk hvk
    have h1 := List.all_eq_true.1 hs1Ok k (List.mem_range.2 hk)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    have hscR : sc.srcReadMask[k]'(by omega) = true := by
      have := h1.resolve_left (by simp [hvk])
      simpa [Array.getD, show k < sc.srcReadMask.size by omega] using this
    exact hscInv.srcReadPerm k hk hscR
  have hsrc2RPerm : ∀ k < L.src2Count, vc.src2ReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true := by
    intro k hk hvk
    have h1 := List.all_eq_true.1 hs2Ok k (List.mem_range.2 hk)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    have hscR : sc.src2ReadMask[k]'(by omega) = true := by
      have := h1.resolve_left (by simp [hvk])
      simpa [Array.getD, show k < sc.src2ReadMask.size by omega] using this
    exact hscInv.src2ReadPerm k hk hscR
  have hsrc3RPerm : ∀ k < L.src3Count, vc.src3ReadMask.getD k false = true →
      Memory.rangeAllowed mem₀.readable (src3P + X86.signExtend32 L.src3Disp0.toUInt32 + UInt64.ofNat (8 * k)) 8 = true := by
    intro k hk hvk
    have h1 := List.all_eq_true.1 hs3Ok k (List.mem_range.2 hk)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    have hscR : sc.src3ReadMask[k]'(by omega) = true := by
      have := h1.resolve_left (by simp [hvk])
      simpa [Array.getD, show k < sc.src3ReadMask.size by omega] using this
    exact hscInv.src3ReadPerm k hk hscR
  obtain ⟨xmms', memV, hvecEx, hvcInv⟩ := foldlM_symStepVecU64_sound hok hdstP hsrcP hsrc2P hsrc3P
    hdstRPerm hdstWPerm hsrcRPerm hsrc2RPerm hsrc3RPerm hdisjVc1 hdisjVc2 hdisjVc3 hvcInv0 hvc
  have hvcMemSz := hvcInv.dstMemSz
  have hmemEq : memV = mem' := by
    apply memory_eq_of_u64_rows (L := L) (mem₀ := mem₀) (dstP := dstP)
      hvcInv.perms hscInv.perms hvcInv.memOutside hscInv.memOutside
    intro r hr l
    have hrow := List.all_eq_true.1 hrowsOk r (List.mem_range.2 hr)
    simp only [Bool.and_eq_true, beq_iff_eq] at hrow
    have hrowEq : sc.dstMem[r]'(by omega) = vc.dstMem[r]'(by omega) := by
      have heq := hrow.2
      rw [Array.getElem?_eq_getElem (by omega : r < sc.dstMem.size),
          Array.getElem?_eq_getElem (by omega : r < vc.dstMem.size)] at heq
      exact Option.some.inj heq
    obtain ⟨hltSc, hscEv⟩ := hscInv.dstMemVal r hr l
    obtain ⟨_, hvcEv⟩ := hvcInv.dstMemVal r hr l
    rw [hvcEv, hscEv, ← hrowEq]
    exact evalDagU64_ext hscInv.dagWf hvcInv.dagWf hvcInv.dagExt _ _ hltSc
  subst hmemEq
  exact ⟨xmms', hvecEx, hvcInv.realXmmsSz, hscInv.envDead⟩

/-! ## 5. Whole-function & whole-program lockstep simulation (`optFunc_spec`, `optProgram_eval_eq`, `optProgram_sim`) -/

private theorem readBack_agree {core : X86.Core} :
    ∀ {reads : List (VReg × X86.GPR)} {ρ₁ ρ₂ : Env} {u : VReg},
      (u ∈ reads.map Prod.fst ∨ ρ₁[u]? = ρ₂[u]?) →
      (readBack core ρ₁ reads)[u]? = (readBack core ρ₂ reads)[u]?
  | [], _, _, _, h => by simp at h; exact h
  | (x, r) :: rest, ρ₁, ρ₂, u, h => by
      change (readBack core (ρ₁.insert x (core.readReg r)) rest)[u]? =
        (readBack core (ρ₂.insert x (core.readReg r)) rest)[u]?
      apply readBack_agree
      by_cases hmem : u ∈ rest.map Prod.fst
      · exact .inl hmem
      · right
        by_cases hxu : x = u
        · subst hxu; simp
        · rw [env_insert_ne hxu, env_insert_ne hxu]
          rcases h with hm | heq
          · simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact absurd rfl hxu
            · exact absurd hm' hmem
          · exact heq

private theorem readBack_congr {D : List VReg} (core : X86.Core) {ρ σ : Env}
    (heq : EnvEq D ρ σ) (reads : List (VReg × X86.GPR)) :
    EnvEq D (readBack core ρ reads) (readBack core σ reads) := by
  induction reads generalizing ρ σ with
  | nil => exact heq
  | cons r rs ih => exact ih (heq.insert r.1 (core.readReg r.2))

private theorem execBound_congr_uses {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {fl : X86.ByteEval.Flags} {parts : List (X86.Op × List (Bound VReg))}
    (heq : EnvEq D ρ σ)
    (huses : ∀ p ∈ parts, ∀ b ∈ p.2, ∀ u ∈ b.uses, ρ[u]? = σ[u]?)
    (hx : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∃ σ', execBound parts σ mem ctx = some (σ', mem', fl) ∧
      EnvEq D ρ' σ' ∧
      (∀ (u : VReg), ρ[u]? = σ[u]? → ρ'[u]? = σ'[u]?) ∧
      (∀ (d : VReg), (∃ p ∈ parts, ∃ b ∈ p.2, d ∈ b.defs) → ρ'[d]? = σ'[d]?) := by
  unfold execBound at hx ⊢
  simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hx ⊢
  obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hx
  have htake : ∀ {q0 : Placer} {r : X86.GPR} {q1 : Placer},
      q0.take = some (r, q1) → q1.loads = q0.loads ∧ q1.reads = q0.reads := by
    intro q0 r q1 ht; unfold Placer.take at ht; split at ht <;> cases ht; exact ⟨rfl, rfl⟩
  have huse : ∀ {q0 : Placer} {x : VReg} {r : X86.GPR} {q1 : Placer},
      q0.use x = some (r, q1) → q1.loads = (r, x) :: q0.loads ∧ q1.reads = q0.reads := by
    intro q0 x r q1 hu
    simp only [Placer.use, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨⟨r', q'⟩, ht, rfl, rfl⟩ := hu
    exact ⟨by simp [(htake (q1 := q') ht).1], (htake (q1 := q') ht).2⟩
  have ham : ∀ {q0 : Placer} {am : Amode VReg} {m : X86.MemAddr} {q1 : Placer},
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ u ∈ am.regs, ρ[u]? = σ[u]?) →
      q0.amode am = some (m, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧ q1.reads = q0.reads := by
    intro q0 am m q1 hq ha h
    rcases am with ⟨base, index, disp⟩
    cases base with
    | none =>
        cases index with
        | none =>
            simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h; exact ⟨hq, rfl⟩
        | some iv =>
            rcases iv with ⟨ix, sc⟩
            simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, hu, _, _, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := huse hu
            refine ⟨fun p hp => ?_, hr⟩
            rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
            · exact ha ix (by simp [Amode.regs])
            · exact hq p hp
    | some bv =>
        cases bv with
        | ctx =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h; exact ⟨hq, rfl⟩
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu, _, _, _, rfl⟩ := h
                obtain ⟨hl, hr⟩ := huse hu
                refine ⟨fun p hp => ?_, hr⟩
                rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha ix (by simp [Amode.regs])
                · exact hq p hp
        | r br =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu1, _, rfl⟩ := h
                obtain ⟨hl, hr⟩ := huse hu1
                refine ⟨fun p hp => ?_, hr⟩
                rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha br (by simp [Amode.regs])
                · exact hq p hp
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu1, ⟨_, _⟩, hu2, _, _, _, rfl⟩ := h
                obtain ⟨hl1, hr1⟩ := huse hu1
                obtain ⟨hl2, hr2⟩ := huse hu2
                refine ⟨fun p hp => ?_, hr2.trans hr1⟩
                rw [hl2] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha ix (by simp [Amode.regs])
                · rw [hl1] at hp; rcases List.mem_cons.1 hp with rfl | hp
                  · exact ha br (by simp [Amode.regs])
                  · exact hq p hp
  have hbnd : ∀ {q0 : Placer} {b : Bound VReg} {a : Option X86.Arg} {q1 : Placer},
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      q0.bound b = some (a, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d ∈ b.defs, d ∈ q1.reads.map Prod.fst) := by
    intro q0 b a q1 hq hbu h
    cases b with
    | input _ x =>
        cases x with
        | r v =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := huse hu
            refine ⟨fun p hp => ?_, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
            rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
            · exact hbu v (by simp [Bound.uses, XArg.regs])
            · exact hq p hp
        | m am =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, ha, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := ham hq (fun u hu => hbu u (by simpa [Bound.uses, XArg.regs] using hu)) ha
            exact ⟨hl, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
        | i _ =>
            simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
            exact ⟨hq, fun _ => id, fun _ hd => by simp [Bound.defs] at hd⟩
    | output _ y =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, ht, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := htake ht
        refine ⟨fun p hp => hq p (hl ▸ hp), fun d hd => List.mem_cons_of_mem _ (hr ▸ hd), fun d hd => ?_⟩
        simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | tied _ x y =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := huse hu
        refine ⟨fun p hp => ?_, fun d hd => List.mem_cons_of_mem _ (hr ▸ hd), fun d hd => ?_⟩
        · rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
          · exact hbu x (by simp [Bound.uses])
          · exact hq p hp
        · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | memory _ am =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, ha, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := ham hq (fun u hu => hbu u (by simpa [Bound.uses] using hu)) ha
        exact ⟨hl, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
    | fixedUse _ x =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨fun p hp => ?_, fun _ => id, fun _ hd => by simp [Bound.defs] at hd⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hbu x (by simp [Bound.uses])
        · exact hq p hp
    | fixedDef _ y =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨hq, fun d hd => List.mem_cons_of_mem _ hd, fun d hd => ?_⟩
        simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | fixedTied _ x y =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨fun p hp => ?_, fun d hd => List.mem_cons_of_mem _ hd, fun d hd => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact hbu x (by simp [Bound.uses])
          · exact hq p hp
        · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
  have hbnds : ∀ (bs : List (Bound VReg)) (q0 q1 : Placer) (as1 : List X86.Arg),
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ b ∈ bs, ∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      q0.bounds bs = some (as1, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d, (∃ b ∈ bs, d ∈ b.defs) → d ∈ q1.reads.map Prod.fst) := by
    intro bs; induction bs with
    | nil =>
        intro q0 q1 _ hq _ h; simp only [Placer.bounds, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h; exact ⟨hq, fun _ => id, fun _ ⟨_, hb, _⟩ => by cases hb⟩
    | cons b bs ih =>
        intro q0 q1 _ hq hbu h
        simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, qm⟩, hpb, ⟨_, q2⟩, hpbs, _, rfl⟩ := h
        obtain ⟨hl1, hr1, hd1⟩ := hbnd hq (hbu b List.mem_cons_self) hpb
        obtain ⟨hl2, hr2, hd2⟩ := ih qm q2 _ hl1 (fun b' hb' => hbu b' (List.mem_cons_of_mem _ hb')) hpbs
        refine ⟨hl2, fun d h => hr2 d (hr1 d h), fun d ⟨b', hb', hdef⟩ => ?_⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hr2 d (hd1 d hdef)
        · exact hd2 d ⟨b', hb', hdef⟩
  have hpart : ∀ (ps : List (X86.Op × List (Bound VReg))) (ms ms' : List (X86.Op × List X86.Arg)) (q0 q1 : Placer),
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ p ∈ ps, ∀ b ∈ p.2, ∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      ps.foldlM placePart (ms, q0) = some (ms', q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d, (∃ p ∈ ps, ∃ b ∈ p.2, d ∈ b.defs) → d ∈ q1.reads.map Prod.fst) := by
    intro ps; induction ps with
    | nil =>
        intro _ _ q0 q1 hq _ hf
        simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨_, rfl⟩ := hf; exact ⟨hq, fun _ => id, fun _ ⟨_, hp, _⟩ => by cases hp⟩
    | cons pt pts ih =>
        intro ms ms' q0 q1 hq hu hf
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        obtain ⟨⟨ms1, qm⟩, hp1, hfr⟩ := hf
        simp only [placePart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
        obtain ⟨⟨as1, qm'⟩, hbf, _, rfl⟩ := hp1
        obtain ⟨hl1, hr1, hd1⟩ := hbnds pt.2 q0 qm' as1 hq (hu pt List.mem_cons_self) hbf
        obtain ⟨hl2, hr2, hd2⟩ := ih _ ms' qm' q1 hl1 (fun p hp => hu p (List.mem_cons_of_mem _ hp)) hfr
        refine ⟨hl2, fun d h => hr2 d (hr1 d h), fun d ⟨p, hp, b, hb, hdef⟩ => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hr2 d (hd1 d ⟨b, hb, hdef⟩)
        · exact hd2 d ⟨p, hp, b, hb, hdef⟩
  obtain ⟨hloads, _, hreads⟩ := hpart parts [] margs _ pl (fun _ h => by cases h) huses hfold
  have hvalsEq : pl.loads.mapM (loadValue σ) = some vals := by
    rw [← hvals]
    have hcongr : ∀ ls : List (X86.GPR × VReg), (∀ p ∈ ls, ρ[p.2]? = σ[p.2]?) →
        ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons p ps ih =>
          intro hp
          simp only [List.mapM_cons, loadValue, (hp p List.mem_cons_self).symm,
            ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    exact hcongr pl.loads hloads
  refine ⟨readBack core σ pl.reads.reverse,
    ⟨(margs, pl), hfold, vals, hvalsEq, u, hguard, (core, fl'), hrun, rfl, rfl, rfl⟩,
    readBack_congr core heq pl.reads.reverse,
    fun v hv => readBack_agree (.inr hv),
    fun d hd => readBack_agree (.inl (by simpa [List.map_reverse, List.mem_reverse] using hreads d hd))⟩

private theorem bindRow_uses_sub' {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hb : bindRow o defs args = some bs) :
    ∀ b ∈ bs, ∀ u ∈ b.uses, u ∈ args.flatMap XArg.regs := by
  have hslots : ∀ (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg)),
      bindSlots ss ds as = some (out, ds', as') →
      (∀ b ∈ out, ∀ u ∈ b.uses, u ∈ as.flatMap XArg.regs) ∧
      (∀ u ∈ as'.flatMap XArg.regs, u ∈ as.flatMap XArg.regs) := by
    intro ss; induction ss with
    | nil =>
        intro ds as out ds' as' h; simp [bindSlots] at h; obtain ⟨rfl, _, rfl⟩ := h
        exact ⟨(fun _ hb' => by cases hb'), fun _ hu => hu⟩
    | cons s ss ih =>
        intro ds as out ds' as' h
        unfold bindSlots at h
        cases hrole : s.role <;> simp only [hrole] at h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
              refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
              rcases List.mem_cons.1 hb' with rfl | hb'
              · exact List.mem_append_left _ hu
              · exact List.mem_append_right _ (h1 b hb' u hu)
        · cases as with
          | nil =>
              cases ds with
              | nil => cases h
              | cons d ds1 =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' u hu => ?_, h2⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp [Bound.uses] at hu
                  · exact h1 b hb' u hu
          | cons a as1 =>
              cases a with
              | m am =>
                  by_cases hmem : s.kinds.contains .mem
                  · simp only [hmem, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at h
                    obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                    obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                    refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                    rcases List.mem_cons.1 hb' with rfl | hb'
                    · exact List.mem_append_left _ (by simpa [Bound.uses, XArg.regs] using hu)
                    · exact List.mem_append_right _ (h1 b hb' u hu)
                  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
                    cases ds with
                    | nil => cases h
                    | cons d ds1 =>
                        simp only [Functor.map, Option.map_eq_some_iff] at h
                        obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                        obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                        refine ⟨fun b hb' u hu => ?_, h2⟩
                        rcases List.mem_cons.1 hb' with rfl | hb'
                        · simp [Bound.uses] at hu
                        · exact h1 b hb' u hu
              | _ =>
                  cases ds with
                  | nil => cases h
                  | cons d ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' u hu => ?_, h2⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp [Bound.uses] at hu
                      · exact h1 b hb' u hu
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  cases ds with
                  | nil => cases h
                  | cons d ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.uses, List.mem_singleton] at hu; subst hu
                        exact List.mem_append_left _ (by simp [XArg.regs])
                      · exact List.mem_append_right _ (h1 b hb' u hu)
              | m am =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · exact List.mem_append_left _ (by simpa [Bound.uses, XArg.regs] using hu)
                  · exact List.mem_append_right _ (h1 b hb' u hu)
              | i _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
              refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
              rcases List.mem_cons.1 hb' with rfl | hb'
              · exact List.mem_append_left _ hu
              · exact List.mem_append_right _ (h1 b hb' u hu)
  have himp : ∀ (is : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)),
      bindImplicits is ds as = some out → ∀ b ∈ out, ∀ u ∈ b.uses, u ∈ as.flatMap XArg.regs := by
    intro is; induction is with
    | nil =>
        intro ds as out h; cases ds <;> cases as <;> simp [bindImplicits] at h
        subst h; intro _ hb'; cases hb'
    | cons imp is ih =>
        intro ds as out h
        unfold bindImplicits at h
        cases hr : imp.role.reads <;> cases hw : imp.role.writes <;> simp only [hr, hw] at h
        · cases h
        · cases ds with
          | nil => cases h
          | cons _ ds1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨rest, h1, rfl⟩ := h
              intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
              · simp [Bound.uses] at hu
              · exact ih _ _ _ h1 b hb' u hu
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨rest, h1, rfl⟩ := h
                  intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp only [Bound.uses, List.mem_singleton] at hu; subst hu; simp [XArg.regs]
                  · exact List.mem_append_right _ (ih _ _ _ h1 b hb' u hu)
              | _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  cases ds with
                  | nil => cases h
                  | cons _ ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨rest, h1, rfl⟩ := h
                      intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.uses, List.mem_singleton] at hu; subst hu; simp [XArg.regs]
                      · exact List.mem_append_right _ (ih _ _ _ h1 b hb' u hu)
              | _ => cases h
  simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨bs1, ds', as'⟩, hs, bs2, hi, rfl⟩ := hb
  obtain ⟨h1, h2⟩ := hslots _ _ _ _ _ _ hs
  have h3 := himp _ _ _ _ hi
  intro b hb' u hu
  rcases List.mem_append.1 hb' with hb1 | hb2
  · exact h1 b hb1 u hu
  · exact h2 u (h3 b hb2 u hu)

private theorem bindRow_defs_mem {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hb : bindRow o defs args = some bs) :
    ∀ d ∈ defs, ∃ b ∈ bs, d ∈ b.defs := by
  have hslots : ∀ (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg)),
      bindSlots ss ds as = some (out, ds', as') →
      ∀ d ∈ ds, (∃ b ∈ out, d ∈ b.defs) ∨ d ∈ ds' := by
    intro ss; induction ss with
    | nil =>
        intro ds as out ds' as' h; simp [bindSlots] at h; obtain ⟨rfl, rfl, _⟩ := h
        exact fun _ hd => .inr hd
    | cons s ss ih =>
        intro ds as out ds' as' h
        unfold bindSlots at h
        cases hrole : s.role <;> simp only [hrole] at h
        · cases as with
          | nil => cases h
          | cons _ as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
              · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              · exact .inr hd'
        · cases as with
          | nil =>
              cases ds with
              | nil => cases h
              | cons d0 ds1 =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                  · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                  · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                    · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                    · exact .inr hd'
          | cons a as1 =>
              cases a with
              | m _ =>
                  by_cases hmem : s.kinds.contains .mem
                  · simp only [hmem, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at h
                    obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                    intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                    · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                    · exact .inr hd'
                  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
                    cases ds with
                    | nil => cases h
                    | cons d0 ds1 =>
                        simp only [Functor.map, Option.map_eq_some_iff] at h
                        obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                        intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                        · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                        · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                          · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                          · exact .inr hd'
              | _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                        · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                        · exact .inr hd'
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                        · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                        · exact .inr hd'
              | m _ =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                  · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                  · exact .inr hd'
              | i _ => cases h
        · cases as with
          | nil => cases h
          | cons _ as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
              · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              · exact .inr hd'
  have himp : ∀ (is : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)),
      bindImplicits is ds as = some out → ∀ d ∈ ds, ∃ b ∈ out, d ∈ b.defs := by
    intro is; induction is with
    | nil =>
        intro ds as out h; cases ds <;> cases as <;> simp [bindImplicits] at h
        intro _ hd; cases hd
    | cons imp is ih =>
        intro ds as out h
        unfold bindImplicits at h
        cases hr : imp.role.reads <;> cases hw : imp.role.writes <;> simp only [hr, hw] at h
        · cases h
        · cases ds with
          | nil => cases h
          | cons d0 ds1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨rest, h1, rfl⟩ := h
              intro d hd; rcases List.mem_cons.1 hd with rfl | hd
              · exact ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
              · obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd; exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨rest, h1, rfl⟩ := h
                  intro d hd; obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd
                  exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              | _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨rest, h1, rfl⟩ := h
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd; exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              | _ => cases h
  simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨bs1, ds', as'⟩, hs, bs2, hi, rfl⟩ := hb
  intro d hd
  rcases hslots _ _ _ _ _ _ hs d hd with ⟨b, hb1, hbd⟩ | hd'
  · exact ⟨b, List.mem_append_left _ hb1, hbd⟩
  · obtain ⟨b, hb2, hbd⟩ := himp _ _ _ _ hi d hd'
    exact ⟨b, List.mem_append_right _ hb2, hbd⟩

private theorem evalAmode_congr' {ρ σ : Env} {ctx : Word} {am : Amode VReg}
    (h : ∀ u ∈ am.regs, ρ[u]? = σ[u]?) :
    evalAmode ρ ctx am = evalAmode σ ctx am := by
  rw [evalAmode_eq_evalPrefix, evalAmode_eq_evalPrefix]
  congr 1
  apply evalPrefix_congr
  intro r hr
  apply h r
  simp only [Amode.regs, AddrPrefix.uses, List.mem_append] at hr ⊢
  rcases hr with hr | hr
  · left; cases hbase : am.base <;> simp [hbase] at hr ⊢
    rename_i b; cases b <;> simp at hr ⊢; exact hr
  · right; cases hidx : am.index <;> simp [hidx] at hr ⊢; exact hr

private theorem inst_exec_congr {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} (heq : EnvEq D ρ σ) (hav : ∀ u ∈ i.uses, u ∉ D)
    {ext : ExternSpec.ExternEnv} (hx : i.exec ρ mem ctx ext = some (ρ', mem')) :
    ∃ σ', i.exec σ mem ctx ext = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  have huEq : ∀ u ∈ i.uses, ρ[u]? = σ[u]? := fun u hu => heq u (hav u hu)
  cases i with
  | op o defs args =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨bs, hb, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun p hp b hb' u hu => by
          simp at hp; subst hp
          exact huEq u (by simpa [Inst.uses, xargsRegs] using bindRow_uses_sub' hb b hb' u hu)) hex
      exact ⟨σ', ⟨bs, hb, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨pb, hpb, cb, hcb, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun q hq b hb' u hu => by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact huEq u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inl (bindRow_uses_sub' hpb b hb' u hu))
          · simp at hq; subst hq
            exact huEq u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inr (bindRow_uses_sub' hcb b hb' u hu))) hex
      exact ⟨σ', ⟨pb, hpb, cb, hcb, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | chain parts =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨bss, hbp, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      have hbpSub : ∀ (ps : List (X86.Op × List VReg × List (XArg VReg))) (bs : List (X86.Op × List (Bound VReg))),
          bindParts ps = some bs →
          ∀ q ∈ bs, ∀ b ∈ q.2, ∀ u ∈ b.uses, u ∈ ps.flatMap fun p => xargsRegs p.2.2 := by
        intro ps; induction ps with
        | nil => intro bs h; simp [bindParts] at h; subst h; intro _ hq; cases hq
        | cons pt pts ih =>
            intro bs h
            simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, pure, Option.some.injEq] at h
            obtain ⟨⟨_, b0⟩, ⟨b0', hb0, hpair⟩, bs', hbs', rfl⟩ := h; cases hpair
            intro q hq b hb' u hu
            rcases List.mem_cons.1 hq with rfl | hq
            · exact List.mem_append_left _ (by simpa [xargsRegs] using bindRow_uses_sub' hb0 b hb' u hu)
            · exact List.mem_append_right _ (ih bs' hbs' q hq b hb' u hu)
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun q hq b hb' u hu => huEq u (by simpa [Inst.uses] using hbpSub parts bss hbp q hq b hb' u hu)) hex
      exact ⟨σ', ⟨bss, hbp, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | move dst src =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hx
      exact ⟨σ.insert dst v, ⟨v, (huEq src (by simp [Inst.uses])).symm.trans hv, rfl, rfl⟩, heq.insert dst v⟩
  | zero x =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨⟨core, fl⟩, hr, rfl, rfl⟩ := hx
      exact ⟨σ.insert x (core.readReg .rax), ⟨(core, fl), hr, rfl, rfl⟩, heq.insert x (core.readReg .rax)⟩
  | vec16 vop dst src1 src2 =>
      have hd : evalAmode σ ctx dst = evalAmode ρ ctx dst :=
        (evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, hu])).symm
      have hs1 : src1.mapM (evalAmode σ ctx) = src1.mapM (evalAmode ρ ctx) := by
        cases h1 : src1 with
        | none => rfl
        | some a =>
            show (evalAmode σ ctx a).map some = (evalAmode ρ ctx a).map some
            rw [(evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, h1, hu])).symm]
      have hs2 : src2.mapM (evalAmode σ ctx) = src2.mapM (evalAmode ρ ctx) := by
        cases h2 : src2 with
        | none => rfl
        | some a =>
            show (evalAmode σ ctx a).map some = (evalAmode ρ ctx a).map some
            rw [(evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, h2, hu])).symm]
      simp only [Inst.exec, hd, hs1, hs2, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨d, hd', s1, hs1', s2, hs2', m', hm', rfl, rfl⟩ := hx
      exact ⟨σ, ⟨d, hd', s1, hs1', s2, hs2', m', hm', rfl, rfl⟩, heq⟩
  | vec _ => simp [Inst.exec] at hx
  | call _ _ _ => simp [Inst.exec] at hx
  | externCall k args rets =>
      have hread : ∀ (xs : List VReg), (∀ u ∈ xs, u ∉ D) → xs.mapM (fun x => σ[x]?) = xs.mapM (fun x => ρ[x]?) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro hxs
            have hx0 : σ[x]? = ρ[x]? := (heq x (hxs x List.mem_cons_self)).symm
            have htl := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
            simp only [List.mapM_cons, hx0, bind] at htl ⊢
            cases ρ[x]? <;> simp [htl]
      have hbpCon : ∀ ps vs (r1 r2 r1' : Env), EnvEq D r1 r2 → Lir.bindParams r1 ps vs = some r1' →
          ∃ r2', Lir.bindParams r2 ps vs = some r2' ∧ EnvEq D r1' r2' := by
        intro ps; induction ps with
        | nil =>
            intro vs r1 r2 r1' hr hb
            cases vs with
            | nil => simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb; exact ⟨r2, rfl, hr⟩
            | cons _ _ => simp [Lir.bindParams] at hb
        | cons p ps ih =>
            intro vs r1 r2 r1' hr hb
            cases vs with
            | nil => simp [Lir.bindParams] at hb
            | cons v vs => exact ih vs (r1.insert p v) (r2.insert p v) r1' (hr.insert p v) hb
      have hrEq := hread args (fun u hu => hav u (by simpa [Inst.uses] using hu))
      simp only [Inst.exec, hrEq, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨op, hop, u, hguard, argVals, hargs, ⟨retVals, m'⟩, hk, ρ1, hbp, rfl, rfl⟩ := hx
      obtain ⟨σ1, hbp2, heq'⟩ := hbpCon rets retVals ρ σ ρ1 heq hbp
      exact ⟨σ1, ⟨op, hop, u, hguard, argVals, hargs, (retVals, m'), hk, σ1, hbp2, rfl, rfl⟩, heq'⟩

private theorem execJcc_congr {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg} {c : X86.Condition} {taken : Bool}
    (heq : EnvEq D ρ σ) (hav : ∀ u ∈ (Term.jcc p pargs defs c ⟨0, []⟩ ⟨0, []⟩).uses, u ∉ D)
    (hx : execJcc p pargs defs c ρ mem ctx = some (ρ', mem', taken)) :
    ∃ σ', execJcc p pargs defs c σ mem ctx = some (σ', mem', taken) ∧ EnvEq D ρ' σ' := by
  unfold execJcc at hx ⊢
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
  obtain ⟨bs, hb, ⟨r1, m1, fl⟩, hex, t, ht, rfl, rfl, rfl⟩ := hx
  obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
    (fun q hq b hb' u hu => by
      simp at hq; subst hq
      exact heq u (hav u (by simpa [Term.uses, xargsRegs] using bindRow_uses_sub' hb b hb' u hu))) hex
  exact ⟨σ', ⟨bs, hb, (σ', m1, fl), hex', t, ht, rfl, rfl, rfl⟩, heq'⟩


private theorem shiftLabel_zero (l0 : Label) : shiftLabel l0 0 = 0 := by
  simp [shiftLabel]

private theorem shiftLabel_le_iff (l0 t k : Label) :
    decide (shiftLabel l0 t ≤ shiftLabel l0 k) = decide (t ≤ k) := by
  unfold shiftLabel
  by_cases ht : t ≤ l0 <;> by_cases hk : k ≤ l0
  · simp only [ht, hk, ↓reduceIte]
  · simp only [ht, hk, ↓reduceIte]
    have hlt : t < k := Nat.lt_of_le_of_lt ht (Nat.lt_of_not_le hk)
    have h1 : t ≤ k + 3 := Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right k 3)
    have h2 : t ≤ k := Nat.le_of_lt hlt
    simp [h1, h2]
  · simp only [ht, hk, ↓reduceIte]
    have hlt : k < t := Nat.lt_of_le_of_lt hk (Nat.lt_of_not_le ht)
    have h1 : ¬ t + 3 ≤ k := Nat.not_le_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right t 3))
    have h2 : ¬ t ≤ k := Nat.not_le_of_gt hlt
    simp [h1, h2]
  · simp only [ht, hk, ↓reduceIte]
    by_cases htk : t ≤ k
    · have h1 : t + 3 ≤ k + 3 := Nat.add_le_add_right htk 3
      simp [htk, h1]
    · have h1 : ¬ t + 3 ≤ k + 3 := fun h => htk (Nat.le_of_add_le_add_right h)
      simp [htk, h1]

private theorem shiftLabel_le_join_iff (l0 t : Label) :
    decide (shiftLabel l0 t ≤ l0 + 3) = decide (t ≤ l0) := by
  unfold shiftLabel
  by_cases ht : t ≤ l0
  · simp only [ht, ↓reduceIte]
    have h1 : t ≤ l0 + 3 := Nat.le_trans ht (Nat.le_add_right l0 3)
    simp [h1]
  · simp only [ht, ↓reduceIte]
    have h1 : ¬ t + 3 ≤ l0 + 3 := fun h => ht (Nat.le_of_add_le_add_right h)
    simp [h1]

private theorem mapTerm_id (t : Term VReg) : mapTerm id t = t := by
  cases t <;> rfl


private theorem flatMap_split_at {α : Type} (n l0 : Nat) (hl0 : l0 < n)
    (g : Nat → List α) (a b c d : α)
    (hAt : g l0 = [a, b, c, d])
    (hOther : ∀ i < n, i ≠ l0 → ∃ x, g i = [x]) :
    let out := (List.range n).flatMap g
    out[l0]? = some a ∧
    out[l0 + 1]? = some b ∧
    out[l0 + 2]? = some c ∧
    out[l0 + 3]? = some d ∧
    (∀ i < l0, ∀ x, g i = [x] → out[i]? = some x) ∧
    (∀ i, l0 < i → i < n → ∀ x, g i = [x] → out[i + 3]? = some x) := by
  intro out
  have hrange : List.range n = List.range l0 ++ [l0] ++ (List.range (n - l0 - 1)).map (· + (l0 + 1)) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · rw [List.getElem?_range hi, List.append_assoc]
      by_cases hi1 : i < l0
      · rw [List.getElem?_append_left (by simp [hi1]), List.getElem?_range hi1]
      · rw [List.getElem?_append_right (by simp; omega), List.length_range]
        by_cases hi2 : i = l0
        · subst hi2; simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero]
        · have hpos : i - l0 = (i - l0 - 1) + 1 := by omega
          rw [hpos]
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_range (show i - l0 - 1 < n - l0 - 1 by omega), Option.map_some, Option.some.injEq]
          omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hsingleLen : ∀ (xs : List Nat), (∀ i ∈ xs, i < n ∧ i ≠ l0) →
      (xs.flatMap g).length = xs.length := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons y ys ih =>
        intro h
        obtain ⟨hy1, hy2⟩ := h y List.mem_cons_self
        obtain ⟨x, hx⟩ := hOther y hy1 hy2
        simp [List.flatMap_cons, hx, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
  have hsingleGet : ∀ (xs : List Nat), (∀ i ∈ xs, i < n ∧ i ≠ l0) →
      ∀ (k : Nat) (hk : k < xs.length) (x : α), g (xs[k]'hk) = [x] →
      (xs.flatMap g)[k]? = some x := by
    intro xs; induction xs with
    | nil => intro _ k hk; cases hk
    | cons y ys ih =>
        intro h k hk x hx
        obtain ⟨hy1, hy2⟩ := h y List.mem_cons_self
        obtain ⟨x0, hx0⟩ := hOther y hy1 hy2
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero] at hx
            rw [hx] at hx0; cases hx0
            simp [List.flatMap_cons, hx]
        | succ k' =>
            simp only [List.getElem_cons_succ] at hx
            simp only [List.flatMap_cons, hx0, List.singleton_append, List.getElem?_cons_succ]
            exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) k' (by simpa using hk) x hx
  have hpreLen : ((List.range l0).flatMap g).length = l0 := by
    rw [hsingleLen (List.range l0) (fun i hi => by simp only [List.mem_range] at hi; exact ⟨by omega, by omega⟩),
        List.length_range]
  have houtEq : out = (List.range l0).flatMap g ++ [a, b, c, d] ++
      ((List.range (n - l0 - 1)).map (· + (l0 + 1))).flatMap g := by
    show (List.range n).flatMap g = _
    rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hAt]
  rw [houtEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, Nat.sub_self]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 1 - l0 = 1 by omega]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 2 - l0 = 2 by omega]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 3 - l0 = 3 by omega]; rfl
  · intro i hi x hx
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
    exact hsingleGet (List.range l0)
      (fun j hj => by simp only [List.mem_range] at hj; exact ⟨by omega, by omega⟩)
      i (by simpa using hi) x (by simpa using hx)
  · intro i hgt hlt x hx
    have hlen4 : ((List.range l0).flatMap g ++ [a, b, c, d]).length = l0 + 4 := by
      simp [hpreLen]
    rw [List.getElem?_append_right (by omega), hlen4]
    have hidx : i + 3 - (l0 + 4) = i - (l0 + 1) := by omega
    rw [hidx]
    have hmem : ∀ j ∈ (List.range (n - l0 - 1)).map (· + (l0 + 1)), j < n ∧ j ≠ l0 := by
      intro j hj; simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨k, hk, rfl⟩ := hj; exact ⟨by omega, by omega⟩
    have hlt' : i - (l0 + 1) < ((List.range (n - l0 - 1)).map (· + (l0 + 1))).length := by
      simp; omega
    exact hsingleGet _ hmem (i - (l0 + 1)) hlt' x (by
      have heq : ((List.range (n - l0 - 1)).map (· + (l0 + 1)))[i - (l0 + 1)]'hlt' = i := by
        simp; omega
      rwa [heq])


private def xmmAfter (i : Inst VReg) (xmms : X86.Xmms) : X86.Xmms :=
  match i with
  | .vec16 _ _ _ _ => (xmms.clear .xmm0).clear .xmm1
  | .externCall _ _ _ => X86.Xmms.empty
  | _ => xmms

private theorem xmmAfter_size (i : Inst VReg) {xmms : X86.Xmms} (h : xmms.size = 16) :
    (xmmAfter i xmms).size = 16 := by
  cases i <;> simp [xmmAfter, X86.Xmms.size_clear, X86.Xmms.size_empty, h]

private theorem execXmm_of_exec' {ρ ρ' : Env} {xmms : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hx : i.exec ρ mem ctx ext = some (ρ', mem')) :
    i.execXmm ρ xmms mem ctx ext = some (ρ', xmmAfter i xmms, mem') := by
  cases i <;> simpa [xmmAfter] using Inst.execXmm_of_exec (xmms := xmms) hx

private theorem funcHasVec_of_vec {f : Func VReg} {l : Label} {b : Block VReg} {pos : Nat} {vi : VecInst VReg}
    (hb : f.blocks[l]? = some b) (hlt : pos < b.body.size) (heq : b.body[pos]'hlt = .vec vi) :
    funcHasVec f = true := by
  unfold funcHasVec
  have hl : l < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
  have hbEq : f.blocks[l]'hl = b := (Array.getElem?_eq_some_iff.1 hb).2
  rw [List.any_eq_true]
  refine ⟨b, ?_, ?_⟩
  · rw [← hbEq]; exact Array.mem_toList_iff.2 (Array.getElem_mem hl)
  · rw [List.any_eq_true]
    exact ⟨b.body[pos]'hlt, Array.mem_toList_iff.2 (Array.getElem_mem hlt), by simp [heq]⟩

private theorem execXmm_to_exec {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hnv : ∀ vi, i ≠ .vec vi)
    (hx : i.execXmm ρ xmms mem ctx ext = some (ρ', xmms', mem')) :
    i.exec ρ mem ctx ext = some (ρ', mem') ∧ xmms' = xmmAfter i xmms := by
  cases h : i.exec ρ mem ctx ext with
  | some rm =>
      have h1 := execXmm_of_exec' (xmms := xmms) h
      rw [h1] at hx; cases hx; exact ⟨rfl, rfl⟩
  | none =>
      have h1 := Inst.execXmm_none_of_exec_none (xmms := xmms) hnv h
      rw [h1] at hx; cases hx

private theorem exec_of_empty {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (h : i.exec ρ mem ctx = some (ρ', mem')) :
    i.exec ρ mem ctx ext = some (ρ', mem') := by
  cases i with
  | externCall _ _ _ => simp [Inst.exec, ExternSpec.ExternEnv.empty] at h
  | _ => exact h

private theorem exec_to_empty {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hne : ∀ id a r, i ≠ .externCall id a r)
    (h : i.exec ρ mem ctx ext = some (ρ', mem')) : i.exec ρ mem ctx = some (ρ', mem') := by
  cases i with
  | externCall _ _ _ => exact absurd rfl (hne _ _ _)
  | _ => exact h

private theorem execXmm_preserves_size {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hsz : xmms.size = 16)
    (hx : i.execXmm ρ xmms mem ctx ext = some (ρ', xmms', mem')) : xmms'.size = 16 := by
  cases i with
  | vec vi =>
      cases vi <;>
        simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx
      · obtain ⟨a, _, h1⟩ := hx
        cases h1' : mem.read128? a with
        | ok v => simp only [h1', Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl, _⟩ := h1; rw [X86.Xmms.size_set]; exact hsz
        | error _ => simp [h1'] at h1
      · obtain ⟨a, _, v, _, h1⟩ := hx
        cases h1' : mem.write128? a v with
        | ok m => simp only [h1', Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl, _⟩ := h1; exact hsz
        | error _ => simp [h1'] at h1
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
  | call _ _ _ => simp [Inst.execXmm] at hx
  | _ =>
      obtain ⟨_, hxm'⟩ := execXmm_to_exec (fun vi h => by cases h) hx
      rw [hxm']; exact xmmAfter_size _ hsz

private theorem optProgramWith_externs (isa : IsaTarget) (q : VProgram) : (optProgramWith isa q).externs = q.externs := rfl
private theorem optProgram_externs (q : VProgram) : (optProgram q).externs = q.externs := rfl

private theorem step_noncall_eq {p : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hlt : fr.pos < b.body.size)
    (hnc : ∀ g args dsts, b.body[fr.pos]'hlt ≠ .call g args dsts) :
    Xv.step p { mem, ctx, xmms, stack := fr :: rest } =
      match (b.body[fr.pos]'hlt).execXmm fr.env xmms mem ctx (ExternSpec.defaultEnv p.externs) with
      | some (ρ', xmms', mem') =>
          .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env := ρ' } :: rest } false
      | none => .stuck := by
  unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte]
  cases hi : b.body[fr.pos]'hlt with
  | call g args dsts => exact absurd hi (hnc g args dsts)
  | _ => rfl

/-- Star execution of `vec.map Inst.vec` starting at `pos` inside `b` (`0` clock ticks). -/
private theorem star_vecSeq {p : VProgram} {f : Func VReg} {b : Block VReg} {fr : Frame} {rest : List Frame}
    {ctx : Word} {vis : List (VecInst VReg)}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) :
    ∀ (k : Nat) (pre : List (Inst VReg)) (ρ ρ' : Env) (xmms xmms' : X86.Xmms) (mem mem' : Memory),
      b.body.toList = pre ++ vis.map Inst.vec ++ (b.body.toList.drop (pre.length + vis.length)) →
      k = pre.length →
      execVecSeq ρ xmms mem ctx vis = some (ρ', xmms', mem') →
      Sem.Star (Xv.step p) { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr with pos := k + vis.length, env := ρ' } :: rest } := by
  induction vis with
  | nil =>
      intro k _ ρ ρ' xmms xmms' mem mem' _ _ hex
      simp only [execVecSeq, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl, rfl⟩ := hex
      simpa using Sem.Star.refl _
  | cons v vs ih =>
      intro k pre ρ ρ' xmms xmms' mem mem' hbody hk hex
      simp only [execVecSeq, bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ1, xmms1, mem1⟩, hv, hrest⟩ := hex
      have hlt : k < b.body.size := by
        have := congrArg List.length hbody; simp at this; omega
      have hget : b.body[k]'hlt = .vec v := by
        have h1 : b.body.toList[k]? = some (.vec v) := by
          rw [hbody, List.append_assoc, List.getElem?_append_right (by omega),
              hk, Nat.sub_self, List.getElem?_append_left (by simp)]
          simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1
        exact h1
      have hstep : Xv.step p { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } =
          .next { mem := mem1, ctx, xmms := xmms1, stack := { fr with pos := k + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (fr := { fr with pos := k, env := ρ }) hf hb hlt (fun _ _ _ h => by rw [hget] at h; cases h), hget]
        simp [Inst.execXmm, hv]
      have hbody' : b.body.toList = (pre ++ [Inst.vec v]) ++ vs.map Inst.vec ++
          b.body.toList.drop ((pre ++ [Inst.vec v]).length + vs.length) := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody
      have htail := ih (k + 1) (pre ++ [Inst.vec v]) ρ1 ρ' xmms1 xmms' mem1 mem' hbody' (by simp [hk]) hrest
      have hfin : k + 1 + vs.length = k + (v :: vs).length := by simp; omega
      rw [hfin] at htail
      exact Sem.Star.free hstep htail

/-- Star execution of a scalar `List (Inst VReg)` with no `.call` or `.vec` instructions (`0` clock ticks). -/
private theorem star_execSeq {p : VProgram} {f : Func VReg} {b : Block VReg} {fr : Frame} {rest : List Frame}
    {ctx : Word} {is : List (Inst VReg)}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) :
    ∀ (k : Nat) (pre : List (Inst VReg)) (ρ ρ' : Env) (xmms : X86.Xmms) (mem mem' : Memory),
      xmms.size = 16 →
      b.body.toList = pre ++ is ++ (b.body.toList.drop (pre.length + is.length)) →
      k = pre.length →
      (∀ i ∈ is, (∀ g args dsts, i ≠ .call g args dsts)) →
      execSeq ρ mem ctx is = some (ρ', mem') →
      ∃ xmms', xmms'.size = 16 ∧
        Sem.Star (Xv.step p) { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } 0
          { mem := mem', ctx, xmms := xmms', stack := { fr with pos := k + is.length, env := ρ' } :: rest } := by
  induction is with
  | nil =>
      intro k _ ρ ρ' xmms mem mem' hsz _ _ _ hex
      simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact ⟨xmms, hsz, by simpa using Sem.Star.refl _⟩
  | cons x xs ih =>
      intro k pre ρ ρ' xmms mem mem' hsz hbody hk hnc hex
      simp only [execSeq, bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ1, mem1⟩, hx1, hrest⟩ := hex
      have hlt : k < b.body.size := by
        have := congrArg List.length hbody; simp at this; omega
      have hget : b.body[k]'hlt = x := by
        have h1 : b.body.toList[k]? = some x := by
          rw [hbody, List.append_assoc, List.getElem?_append_right (by omega),
              hk, Nat.sub_self, List.getElem?_append_left (by simp)]
          simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1
        exact h1
      have hxmm1 := execXmm_of_exec' (xmms := xmms) (exec_of_empty (ext := ExternSpec.defaultEnv p.externs) hx1)
      have hstep : Xv.step p { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } =
          .next { mem := mem1, ctx, xmms := xmmAfter x xmms, stack := { fr with pos := k + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (fr := { fr with pos := k, env := ρ }) hf hb hlt
              (fun g a d h => hnc x List.mem_cons_self g a d (hget.symm.trans h)),
            hget, hxmm1]
      have hbody' : b.body.toList = (pre ++ [x]) ++ xs ++
          b.body.toList.drop ((pre ++ [x]).length + xs.length) := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody
      obtain ⟨xmms', hsz', htail⟩ := ih (k + 1) (pre ++ [x]) ρ1 ρ' (xmmAfter x xmms) mem1 mem'
        (xmmAfter_size x hsz) hbody' (by simp [hk]) (fun i hi => hnc i (List.mem_cons_of_mem _ hi)) hrest
      have hfin : k + 1 + xs.length = k + (x :: xs).length := by simp; omega
      rw [hfin] at htail
      exact ⟨xmms', hsz', Sem.Star.free hstep htail⟩

private theorem execSeq_take_succ {ρ ρ1 ρ2 : Env} {mem mem1 mem2 : Memory} {ctx : Word}
    {xs : List (Inst VReg)} {k : Nat} (hlt : k < xs.length)
    (h1 : execSeq ρ mem ctx (xs.take k) = some (ρ1, mem1))
    (h2 : Inst.exec ρ1 mem1 ctx (xs[k]'hlt) = some (ρ2, mem2)) :
    execSeq ρ mem ctx (xs.take (k + 1)) = some (ρ2, mem2) := by
  have htake : xs.take (k + 1) = xs.take k ++ [xs[k]'hlt] := by
    rw [List.take_succ_eq_append_getElem hlt]
  have happ : ∀ (as bs : List (Inst VReg)) (r0 : Env) (m0 : Memory),
      execSeq r0 m0 ctx (as ++ bs) = (execSeq r0 m0 ctx as).bind (fun p => execSeq p.1 p.2 ctx bs) := by
    intro as bs; induction as with
    | nil => intro _ _; simp [execSeq]
    | cons a as ih =>
        intro r0 m0; simp only [List.cons_append, execSeq, bind]
        cases h : Inst.exec r0 m0 ctx a with
        | none => rfl
        | some p => exact ih p.1 p.2
  rw [htake, happ, h1]; simp [execSeq, h2]

/-! ### U64-specific slice congruence, guard-term helper & `FuncOptU64` -/

private theorem symStepScalarU64_uses_defs {L : LayoutU64} {st st' : SymScalarU64} {i : Inst VReg}
    (h : symStepScalarU64 L st i = some st') :
    (∀ u ∈ i.uses, (st.regs.get? u).isSome ∨ u ∈ L.dst.uses ∨
      (L.srcCount ≠ 0 ∧ u ∈ L.src.uses) ∨
      (L.src2Count ≠ 0 ∧ u ∈ L.src2.uses) ∨
      (L.src3Count ≠ 0 ∧ u ∈ L.src3.uses)) ∧
    (∀ u, (st'.regs.get? u).isSome → (st.regs.get? u).isSome ∨ u ∈ i.defs) := by
  have hregsIn : ∀ (am : Amode VReg) (p : AddrPrefix), am.base = p.base → am.index = p.index →
      ∀ u ∈ am.regs, u ∈ p.uses := by
    intro am p hb hi u hu
    simp only [Amode.regs, AddrPrefix.uses, hb, hi, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · left; cases hpb : p.base <;> simp [hpb] at hu ⊢
      rename_i b; cases b <;> simp at hu ⊢; exact hu
    · right; cases hpi : p.index <;> simp [hpi] at hu ⊢; exact hu
  have hsrU : ∀ am nid st1, symReadMem64 L st am = some (nid, st1) →
      st1.regs = st.regs ∧ ∀ u ∈ am.regs, u ∈ L.dst.uses ∨
        (L.srcCount ≠ 0 ∧ u ∈ L.src.uses) ∨
        (L.src2Count ≠ 0 ∧ u ∈ L.src2.uses) ∨
        (L.src3Count ≠ 0 ∧ u ∈ L.src3.uses) := by
    intro am nid st1 hsr
    unfold symReadMem64 at hsr
    cases hdl : L.lookupDstLane am with
    | some _ =>
        simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
        obtain ⟨_, _, hEq⟩ := hsr; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
        obtain ⟨hb, hi, _, _⟩ := lookupDstLaneU64_spec hdl
        exact ⟨rfl, fun u hu => .inl (hregsIn am L.dst hb hi u hu)⟩
    | none =>
        simp only [hdl] at hsr
        cases hsl1 : L.lookupSrcWord am with
        | some _ =>
            simp only [hsl1, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
            obtain ⟨_, _, hEq⟩ := hsr; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
            obtain ⟨hnz, hb, hi, _, _⟩ := lookupWindowWord_spec hsl1
            exact ⟨rfl, fun u hu => .inr (.inl ⟨hnz, hregsIn am L.src hb hi u hu⟩)⟩
        | none =>
            simp only [hsl1] at hsr
            cases hsl2 : L.lookupSrc2Word am with
            | some _ =>
                simp only [hsl2, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
                obtain ⟨_, _, hEq⟩ := hsr; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
                obtain ⟨hnz, hb, hi, _, _⟩ := lookupWindowWord_spec hsl2
                exact ⟨rfl, fun u hu => .inr (.inr (.inl ⟨hnz, hregsIn am L.src2 hb hi u hu⟩))⟩
            | none =>
                simp only [hsl2] at hsr
                cases hsl3 : L.lookupSrc3Word am with
                | some _ =>
                    simp only [hsl3, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
                    obtain ⟨_, _, hEq⟩ := hsr; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
                    obtain ⟨hnz, hb, hi, _, _⟩ := lookupWindowWord_spec hsl3
                    exact ⟨rfl, fun u hu => .inr (.inr (.inr ⟨hnz, hregsIn am L.src3 hb hi u hu⟩))⟩
                | none => simp [hsl3] at hsr
  have hregsSet : ∀ (dst : VReg) (nid : Nat) (u : VReg),
      ((st.regs.set dst nid).get? u).isSome → (st.regs.get? u).isSome ∨ u = dst := by
    intro dst nid u hu; rw [SymRegsU64.get_set] at hu
    by_cases hud : u = dst
    · exact .inr hud
    · simp only [hud, ↓reduceIte] at hu; exact .inl hu
  unfold symStepScalarU64 at h
  split at h
  · rename_i dst
    injection h with h; subst h
    exact ⟨fun _ hu => by simp [Inst.uses] at hu, fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
  · rename_i dst src
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨nid, hget, rfl⟩ := h
    exact ⟨fun u hu => by simp [Inst.uses] at hu; subst hu; exact .inl (by simp [hget]),
           fun u hu => by simpa [Inst.defs] using hregsSet dst nid u hu⟩
  · rename_i o dst src
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨nid, hget, rfl⟩ := h
      exact ⟨fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu; subst hu; exact .inl (by simp [hget]),
             fun u hu => by simpa [Inst.defs] using hregsSet dst nid u hu⟩
    · cases h
  · rename_i o dst c
    split at h
    · injection h with h; subst h
      exact ⟨fun _ hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu,
             fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
    · cases h
  · rename_i o dst am
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨nid, st1⟩, hsr, rfl⟩ := h
      obtain ⟨hr1, hsu⟩ := hsrU am nid st1 hsr
      refine ⟨fun u hu => ?_, fun u hu => by rw [hr1] at hu; simpa [Inst.defs] using hregsSet dst nid u hu⟩
      simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, XArg.regs] at hu
      exact .inr (hsu u hu)
    · split at h
      · split at h
        · rename_i a b
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨ia, hia, ib, hib, rfl⟩ := h
          refine ⟨fun u hu => ?_, fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
          simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            XArg.regs, Amode.regs, List.mem_append, List.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact .inl (by simp [hia])
          · exact .inl (by simp [hib])
        · cases h
      · cases h
  · rename_i o am src
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, hdl, nid, hget, rfl⟩ := h
      obtain ⟨hb, hi, _, _⟩ := lookupDstLaneU64_spec hdl
      refine ⟨fun u hu => ?_, fun _ hu => .inl hu⟩
      simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact .inr (.inl (hregsIn am L.dst hb hi u hu))
      · exact .inl (by simp [hget])
    · cases h
  · rename_i o am c
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, hdl, rfl⟩ := h
      obtain ⟨hb, hi, _, _⟩ := lookupDstLaneU64_spec hdl
      refine ⟨fun u hu => ?_, fun _ hu => .inl hu⟩
      simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, XArg.regs] at hu
      exact .inr (.inl (hregsIn am L.dst hb hi u hu))
    · cases h
  · rename_i o dst a b
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, hia, _, hib, rfl⟩ := h
      refine ⟨fun u hu => ?_, fun u hu => by simpa [Inst.defs] using hregsSet dst _ u hu⟩
      simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact .inl (by simp [hia])
      · exact .inl (by simp [hib])
    · cases h
  · rename_i o dst a am
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, hia, ⟨ib, st1⟩, hsr, rfl⟩ := h
      obtain ⟨hr1, hsu⟩ := hsrU am ib st1 hsr
      refine ⟨fun u hu => ?_, fun u hu => by rw [hr1] at hu; simpa [Inst.defs] using hregsSet dst _ u hu⟩
      simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
      rcases hu with rfl | hu
      · exact .inl (by simp [hia])
      · exact .inr (hsu u hu)
    · cases h
  · cases h

private theorem execSeq_slow_congr_u64 {L : LayoutU64} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead D : List VReg} {g : GuardFlags}
    (hval : validateU64Slice L slice vec dead = some g)
    (hdstAv : ∀ r ∈ L.dst.uses, r ∉ D)
    (hsrcAv : L.srcCount ≠ 0 → ∀ r ∈ L.src.uses, r ∉ D)
    (hsrc2Av : L.src2Count ≠ 0 → ∀ r ∈ L.src2.uses, r ∉ D)
    (hsrc3Av : L.src3Count ≠ 0 → ∀ r ∈ L.src3.uses, r ∉ D)
    {ρ₀ σ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word}
    (heq : EnvEq D ρ₀ σ₀)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ∃ σ', execSeq σ₀ mem₀ ctx slice = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  have hsym : ∃ sc, symExecScalarU64 L slice = some sc := by
    unfold validateU64Slice at hval
    simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
    exact ⟨sc, hsc⟩
  obtain ⟨sc, hsym⟩ := hsym
  have hstep : ∀ (i : Inst VReg) (st st' : SymScalarU64) (ρ σ ρ1 : Env) (mem mem1 : Memory),
      (∀ u, (st.regs.get? u).isSome → ρ[u]? = σ[u]?) →
      EnvEq D ρ σ →
      symStepScalarU64 L st i = some st' →
      Inst.exec ρ mem ctx i = some (ρ1, mem1) →
      ∃ σ1, Inst.exec σ mem ctx i = some (σ1, mem1) ∧
        (∀ u, (st'.regs.get? u).isSome → ρ1[u]? = σ1[u]?) ∧
        EnvEq D ρ1 σ1 := by
    intro i st st' ρ σ ρ1 mem mem1 hregs henv hst hex1
    obtain ⟨huses, hdefs⟩ := symStepScalarU64_uses_defs hst
    have huseEq : ∀ u ∈ i.uses, ρ[u]? = σ[u]? := fun u hu => by
      rcases huses u hu with h1 | h2 | ⟨hnz, h3⟩ | ⟨hnz, h4⟩ | ⟨hnz, h5⟩
      · exact hregs u h1
      · exact henv u (hdstAv u h2)
      · exact henv u (hsrcAv hnz u h3)
      · exact henv u (hsrc2Av hnz u h4)
      · exact henv u (hsrc3Av hnz u h5)
    cases i with
    | zero dst =>
        rw [exec_zero] at hex1; cases hex1
        refine ⟨σ.insert dst 0, exec_zero σ mem ctx dst, fun u hu => ?_, henv.insert dst 0⟩
        rcases hdefs u hu with h1 | h2
        · by_cases he : dst = u
          · subst he; simp
          · rw [env_insert_ne he, env_insert_ne he]; exact hregs u h1
        · simp only [Inst.defs, List.mem_singleton] at h2; subst h2; simp
    | move dst src =>
        have hsrc : ρ[src]? = σ[src]? := huseEq src (by simp [Inst.uses])
        cases hw : ρ[src]? with
        | none => simp [Inst.exec, hw] at hex1
        | some w =>
            rw [exec_move hw] at hex1; cases hex1
            refine ⟨σ.insert dst w, exec_move (hsrc.symm.trans hw), fun u hu => ?_, henv.insert dst w⟩
            rcases hdefs u hu with h1 | h2
            · by_cases he : dst = u
              · subst he; simp
              · rw [env_insert_ne he, env_insert_ne he]; exact hregs u h1
            · simp only [Inst.defs, List.mem_singleton] at h2; subst h2; simp
    | op o defs args =>
        simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex1
        obtain ⟨bs, hbs, ⟨_, _, fl⟩, hexB, rfl, rfl⟩ := hex1
        obtain ⟨σ1, hexB', henv', hpres, hdefEq⟩ := execBound_congr_uses henv
          (fun p hp b hb u hu => by
            simp only [List.mem_singleton] at hp; subst hp
            exact huseEq u (by simpa [Inst.uses, xargsRegs] using bindRow_uses_sub' hbs b hb u hu)) hexB
        refine ⟨σ1, by simp [Inst.exec, hbs, hexB'], fun u hu => ?_, henv'⟩
        rcases hdefs u hu with h1 | h2
        · exact hpres u (hregs u h1)
        · exact hdefEq u ⟨(o, bs), List.mem_cons_self, bindRow_defs_mem hbs u (by simpa [Inst.defs] using h2)⟩
    | _ => simp [symStepScalarU64] at hst
  have hfold : ∀ (is : List (Inst VReg)) (st st' : SymScalarU64) (ρ σ ρ'' : Env) (mem mem'' : Memory),
      (∀ u, (st.regs.get? u).isSome → ρ[u]? = σ[u]?) →
      EnvEq D ρ σ →
      is.foldlM (symStepScalarU64 L) st = some st' →
      execSeq ρ mem ctx is = some (ρ'', mem'') →
      ∃ σ'', execSeq σ mem ctx is = some (σ'', mem'') ∧ EnvEq D ρ'' σ'' := by
    intro is; induction is with
    | nil =>
        intro _ _ ρ σ ρ'' mem mem'' _ henv _ he
        simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact ⟨σ, rfl, henv⟩
    | cons x xs ih =>
        intro st st' ρ σ ρ'' mem mem'' hregs henv hs he
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
        obtain ⟨stm, hm, hrest⟩ := hs
        simp only [execSeq, bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ρ1, m1⟩, hex1, hexRest⟩ := he
        obtain ⟨σ1, hexσ1, hregs1, henv1⟩ := hstep x st stm ρ σ ρ1 mem m1 hregs henv hm hex1
        obtain ⟨σ'', hexσRest, henv''⟩ := ih stm st' ρ1 σ1 ρ'' m1 mem'' hregs1 henv1 hrest hexRest
        exact ⟨σ'', by simp [execSeq, hexσ1, hexσRest], henv''⟩
  unfold symExecScalarU64 at hsym
  exact hfold slice _ sc ρ₀ σ₀ ρ' mem₀ mem' (fun _ h => by cases h) heq hsym hex

private theorem no_call_in_validated_u64_slice {L : LayoutU64} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead : List VReg} {g : GuardFlags}
    (hval : validateU64Slice L slice vec dead = some g) :
    ∀ i ∈ slice, ∀ fn args dsts, i ≠ .call fn args dsts := by
  unfold validateU64Slice at hval
  simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
  unfold symExecScalarU64 at hsc
  suffices ∀ (is : List (Inst VReg)) (st st' : SymScalarU64),
      is.foldlM (symStepScalarU64 L) st = some st' →
      ∀ i ∈ is, ∀ fn args dsts, i ≠ .call fn args dsts from this slice _ sc hsc
  intro is; induction is with
  | nil => intro _ _ _ _ h; cases h
  | cons x xs ih =>
      intro st st' hf i hi fn args dsts heq
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨stm, hm, hrest⟩ := hf
      rcases List.mem_cons.1 hi with rfl | hi
      · subst heq; simp [symStepScalarU64] at hm
      · exact ih stm st' hrest i hi fn args dsts heq

private theorem no_extern_in_validated_u64_slice {L : LayoutU64} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead : List VReg} {g : GuardFlags}
    (hval : validateU64Slice L slice vec dead = some g) :
    ∀ i ∈ slice, ∀ id args dsts, i ≠ .externCall id args dsts := by
  unfold validateU64Slice at hval
  simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
  unfold symExecScalarU64 at hsc
  suffices ∀ (is : List (Inst VReg)) (st st' : SymScalarU64),
      is.foldlM (symStepScalarU64 L) st = some st' →
      ∀ i ∈ is, ∀ id args dsts, i ≠ .externCall id args dsts from this slice _ sc hsc
  intro is; induction is with
  | nil => intro _ _ _ _ h; cases h
  | cons x xs ih =>
      intro st st' hf i hi id args dsts heq
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨stm, hm, hrest⟩ := hf
      rcases List.mem_cons.1 hi with rfl | hi
      · subst heq; simp [symStepScalarU64] at hm
      · exact ih stm st' hrest i hi id args dsts heq

private theorem guardInstsU64_no_call (L : LayoutU64) (g : GuardFlags) (t1 t2 t3 t4 t5 : VReg) :
    ∀ i ∈ guardInstsU64 L g t1 t2 t3 t4 t5, ∀ fn args dsts, i ≠ .call fn args dsts := by
  unfold guardInstsU64
  cases guardChecksU64 L g with
  | nil => intro _ h; cases h
  | cons c0 rest =>
      cases rest with
      | nil =>
          intro i hi fn args dsts heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> cases heq
      | cons c1 tail =>
          intro i hi fn args dsts heq
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hi
          rcases hi with (rfl | rfl | rfl | rfl) | ⟨⟨p, d, sp⟩, _, hmem⟩
          · cases heq
          · cases heq
          · cases heq
          · cases heq
          · rcases hmem with rfl | rfl | rfl | rfl <;> cases heq

private theorem guardChecksU64_nonempty {L : LayoutU64} {g : GuardFlags} (h : g.any = true) :
    guardChecksU64 L g ≠ [] := by
  unfold GuardFlags.any at h
  unfold guardChecksU64
  cases hn1 : g.needSrc <;> cases hn2 : g.needSrc2 <;> cases hn3 : g.needSrc3 <;> simp_all

private theorem guardTermU64_jcc_shape {L : LayoutU64} {g : GuardFlags} {t3 t5 : VReg}
    {fastL slowL : Label} (hne : guardChecksU64 L g ≠ []) :
    ∃ op args defs cond,
      guardTermU64 L g t3 t5 fastL slowL =
        .jcc op args defs cond { target := fastL } { target := slowL } := by
  unfold guardTermU64
  cases hc : guardChecksU64 L g with
  | nil => exact absurd hc hne
  | cons c0 rest =>
      cases rest with
      | nil => exact ⟨_, _, _, _, rfl⟩
      | cons _ _ => exact ⟨_, _, _, _, rfl⟩

private theorem validateU64Slice_prefixes_defined {L : LayoutU64} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead : List VReg} {g : GuardFlags}
    {ρ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word}
    (hval : validateU64Slice L slice vec dead = some g)
    (hexec : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    L.ok = true ∧
    (g.needSrc = true → L.srcCount ≠ 0) ∧
    (g.needSrc2 = true → L.src2Count ≠ 0) ∧
    (g.needSrc3 = true → L.src3Count ≠ 0) ∧
    (∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP) ∧
    (L.srcCount = 0 ∨ ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP) ∧
    (L.src2Count = 0 ∨ ∃ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P) ∧
    (L.src3Count = 0 ∨ ∃ src3P, evalPrefix ρ₀ ctx L.src3 = some src3P) := by
  unfold validateU64Slice at hval
  simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hval
  obtain ⟨_, hok, _, hdstS, _, hsrcS, _, hsrc2S, _, hsrc3S, _, _, _, _, sc, hsc,
          vc, _, _, hdstT, _, hsrcT, _, hsrc2T, _, hsrc3T, _, _, _, _, _, _, _, _, hg⟩ := hval
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not] at hok hdstS hsrcS hsrc2S hsrc3S hdstT hsrcT hsrc2T hsrc3T
  have hdstT' : ∃ r < L.dstRows.size,
      (sc.dstReadMask.getD r (Row2.replicate false)).lo = true ∨
      (sc.dstReadMask.getD r (Row2.replicate false)).hi = true ∨
      (sc.dstWriteMask.getD r (Row2.replicate false)).lo = true ∨
      (sc.dstWriteMask.getD r (Row2.replicate false)).hi = true := by
    obtain ⟨r, hr, hb⟩ := List.any_eq_true.1 hdstT
    rw [List.mem_range] at hr
    simp only [Bool.or_eq_true] at hb
    rcases hb with ((h | h) | h) | h
    · exact ⟨r, hr, .inl h⟩
    · exact ⟨r, hr, .inr (.inl h)⟩
    · exact ⟨r, hr, .inr (.inr (.inl h))⟩
    · exact ⟨r, hr, .inr (.inr (.inr h))⟩
  have hsrcT' : L.srcCount = 0 ∨ ∃ k < L.srcCount, sc.srcReadMask.getD k false = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrcT
    rcases hsrcT with h0 | ha
    · exact .inl h0
    · obtain ⟨k, hk, hb⟩ := List.any_eq_true.1 ha; exact .inr ⟨k, List.mem_range.1 hk, hb⟩
  have hsrc2T' : L.src2Count = 0 ∨ ∃ k < L.src2Count, sc.src2ReadMask.getD k false = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrc2T
    rcases hsrc2T with h0 | ha
    · exact .inl h0
    · obtain ⟨k, hk, hb⟩ := List.any_eq_true.1 ha; exact .inr ⟨k, List.mem_range.1 hk, hb⟩
  have hsrc3T' : L.src3Count = 0 ∨ ∃ k < L.src3Count, sc.src3ReadMask.getD k false = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsrc3T
    rcases hsrc3T with h0 | ha
    · exact .inl h0
    · obtain ⟨k, hk, hb⟩ := List.any_eq_true.1 ha; exact .inr ⟨k, List.mem_range.1 hk, hb⟩
  obtain ⟨hd, hs1, hs2, hs3⟩ :=
    prefixes_defined_of_scalar_u64 hdstS hsrcS hsrc2S hsrc3S hdstT' hsrcT' hsrc2T' hsrc3T' hsc hexec
  refine ⟨hok, ?_, ?_, ?_, hd, hs1, hs2, hs3⟩
  · intro h; rw [← hg] at h; simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1
  · intro h; rw [← hg] at h; simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1
  · intro h; rw [← hg] at h; simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1

private theorem findBlockPlanU64_spec {b : Block VReg} {sp : PlanU64}
    (h : findBlockPlanU64 b = some sp) :
    b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
    2 ≤ sp.slice.length ∧
    validateU64Slice sp.layout sp.slice sp.vec sp.dead = some sp.guards := by
  unfold findBlockPlanU64 at h
  obtain ⟨_, ⟨rawStart, rawRun⟩, _, _, hsome, _⟩ := List.findSome?_eq_some_iff.1 h
  dsimp only at hsome
  by_cases hlt : (trimRunToMem64 rawStart rawRun).2.length < 2
  · simp [hlt] at hsome
  · simp only [hlt, ↓reduceIte, bind, Option.bind_eq_some_iff, guard, pure] at hsome
    obtain ⟨L, _, vec, _, g, hval, hrest⟩ := hsome
    cases hany : g.any
    · simp only [hany, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_some_iff, Option.some.injEq] at hrest
      obtain ⟨_, _, _, hbeq, rfl⟩ := hrest
      simp only [ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, beq_iff_eq] at hbeq
      exact ⟨hbeq, by dsimp only; omega, hval⟩
    · simp only [hany, ↓reduceIte,
        Option.bind_eq_some_iff, Option.some.injEq] at hrest
      obtain ⟨_, _, _, hbeq, rfl⟩ := hrest
      simp only [ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, beq_iff_eq] at hbeq
      exact ⟨hbeq, by dsimp only; omega, hval⟩

/-- Per-block proof witness for `RegSimdU64.optFunc`. -/
private inductive BlockOptU64 (dead : List VReg) (remap : Label → Label)
    (f' : Func VReg) (l : Label) (b : Block VReg) : Prop where
  | same (b' : Block VReg)
      (hb' : f'.blocks[remap l]? = some b')
      (hpar : b'.params = b.params)
      (hbody : b'.body = b.body)
      (hterm : b'.term = mapTerm remap b.term)
      (havB : ∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
  | noGuard (b' : Block VReg) (sp : PlanU64)
      (hb' : f'.blocks[remap l]? = some b')
      (hpar : b'.params = b.params)
      (hterm : b'.term = mapTerm remap b.term)
      (hbody1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx)
      (hbody2 : b'.body.toList = sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx)
      (hlen : 2 ≤ sp.slice.length)
      (hng : sp.guards.any = false)
      (hval : validateU64Slice sp.layout sp.slice sp.vec sp.dead = some sp.guards)
      (hdeadSub : ∀ d ∈ sp.dead, d ∈ dead)
      (havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead)
      (havD : ∀ r ∈ sp.layout.dst.uses, r ∉ dead)
      (havS1 : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead)
      (havS2 : sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead)
      (havS3 : sp.layout.src3Count ≠ 0 → ∀ r ∈ sp.layout.src3.uses, r ∉ dead)
      (havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
  | guarded (sp : PlanU64) (t1 t2 t3 t4 t5 : VReg) (bGuard bFast bSlow bJoin : Block VReg)
      (hremapSelf : remap l = l)
      (hremapJoin : ∀ t, decide (remap t ≤ l + 3) = decide (t ≤ l))
      (hbG : f'.blocks[l]? = some bGuard)
      (hbF : f'.blocks[l + 1]? = some bFast)
      (hbS : f'.blocks[l + 2]? = some bSlow)
      (hbJ : f'.blocks[l + 3]? = some bJoin)
      (hparG : bGuard.params = b.params)
      (hparF : bFast.params = [])
      (hparS : bSlow.params = [])
      (hparJ : bJoin.params = [])
      (hbody1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx)
      (hbodyG : bGuard.body.toList = sp.pfx ++ guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5)
      (hbodyF : bFast.body.toList = sp.vec.map Inst.vec)
      (hbodyS : bSlow.body.toList = sp.slice)
      (hbodyJ : bJoin.body.toList = sp.sfx)
      (htermG : bGuard.term = guardTermU64 sp.layout sp.guards t3 t5 (l + 1) (l + 2))
      (htermF : bFast.term = .jmp { target := l + 3 })
      (htermS : bSlow.term = .jmp { target := l + 3 })
      (htermJ : bJoin.term = mapTerm remap b.term)
      (hlen : 2 ≤ sp.slice.length)
      (hga : sp.guards.any = true)
      (hval : validateU64Slice sp.layout sp.slice sp.vec sp.dead = some sp.guards)
      (hdeadSub : ∀ d ∈ sp.dead, d ∈ dead)
      (ht1 : t1 ∈ dead) (ht2 : t2 ∈ dead) (ht3 : t3 ∈ dead) (ht4 : t4 ∈ dead) (ht5 : t5 ∈ dead)
      (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht14 : t1 ≠ t4) (ht15 : t1 ≠ t5)
      (ht25 : t2 ≠ t5) (ht35 : t3 ≠ t5) (ht45 : t4 ≠ t5)
      (havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead)
      (havD : ∀ r ∈ sp.layout.dst.uses, r ∉ dead)
      (havS1 : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead)
      (havS2 : sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead)
      (havS3 : sp.layout.src3Count ≠ 0 → ∀ r ∈ sp.layout.src3.uses, r ∉ dead)
      (havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)

private inductive FuncOptU64 (f f' : Func VReg) : Prop where
  | same (h : f' = f)
  | opt (hpar : f'.params = f.params) (hres : f'.results = f.results) (hconv : f'.conv = f.conv)
        (hnoVec : funcHasVec f = false) (hnonEmpty : 0 < f.blocks.size)
        (dead : List VReg) (remap : Label → Label)
        (hzero : remap 0 = 0)
        (hmono : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k))
        (hblocks : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → BlockOptU64 dead remap f' l b)

private theorem funcOptU64_of_optFunc (f : Func VReg) : FuncOptU64 f (optFunc f) := by
  unfold optFunc
  by_cases hpre : funcHasVec f || !hasCandidate f
  · simp only [hpre, ↓reduceIte]; exact .same rfl
  · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
    have hnoVec : funcHasVec f = false := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hpre
      cases hv : funcHasVec f <;> simp_all
    have hnonEmpty : 0 < f.blocks.size := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hpre
      have hc : hasCandidate f = true := by cases h : hasCandidate f <;> simp_all
      unfold hasCandidate at hc
      obtain ⟨b, hb, _⟩ := List.any_eq_true.1 hc
      have hne : f.blocks.toList ≠ [] := fun h => by rw [h] at hb; cases hb
      have : 0 < f.blocks.toList.length := by
        cases hbl : f.blocks.toList with
        | nil => exact absurd hbl hne
        | cons _ _ => simp
      simpa using this
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanU64 b)
    by_cases hallNone : plans.all (fun p => p.2.isNone)
    · change FuncOptU64 f (if plans.all (fun p => p.2.isNone) then _ else _)
      simp only [hallNone, ↓reduceIte]; exact .same rfl
    · change FuncOptU64 f (if plans.all (fun p => p.2.isNone) then _ else _)
      simp only [hallNone, Bool.false_eq_true, ↓reduceIte]
      let guardIdx? : Option Nat :=
        plans.findIdx? fun p => match p.2 with | some sp => sp.guards.any | none => false
      let effPlans := (List.range plans.length).map fun i =>
        match plans[i]? with
        | none => (({ params := [], body := #[], term := .trap } : Block VReg), none)
        | some (b, none) => (b, none)
        | some (b, some sp) =>
            if sp.guards.any then
              if guardIdx? == some i then (b, some sp) else (b, none)
            else (b, some sp)
      let maxV := maxVRegFunc f
      let t1 : VReg := maxV + 1
      let t2 : VReg := maxV + 2
      let t3 : VReg := maxV + 3
      let t4 : VReg := maxV + 4
      let t5 : VReg := maxV + 5
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with
        | some _ => t1 :: t2 :: t3 :: t4 :: t5 :: deadBase
        | none => deadBase
      change FuncOptU64 f (if !effPlans.all (planAvoidsU64 dead) then f else
        match guardIdx? with
        | none => { f with blocks := (effPlans.map (applyNoGuardU64 id)).toArray }
        | some l0 =>
            let remap := shiftLabel l0
            let newBlocks : List (Block VReg) :=
              (List.range effPlans.length).flatMap fun i =>
                match effPlans[i]? with
                | none => []
                | some (b, some sp) =>
                    if i == l0 && sp.guards.any then
                      [ { params := b.params, body := (sp.pfx ++ guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).toArray,
                          term := guardTermU64 sp.layout sp.guards t3 t5 (l0 + 1) (l0 + 2), cold := b.cold },
                        { params := [], body := (sp.vec.map Inst.vec).toArray,
                          term := .jmp { target := l0 + 3 }, cold := b.cold },
                        { params := [], body := sp.slice.toArray,
                          term := .jmp { target := l0 + 3 }, cold := true },
                        { params := [], body := sp.sfx.toArray,
                          term := mapTerm remap b.term, cold := b.cold } ]
                    else [applyNoGuardU64 remap (b, some sp)]
                | some (b, none) => [applyNoGuardU64 remap (b, none)]
            { f with blocks := newBlocks.toArray })
      by_cases hav : effPlans.all (planAvoidsU64 dead)
      · simp only [hav, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hplansLen : plans.length = f.blocks.size := by simp [plans]
        have heffLen : effPlans.length = f.blocks.size := by simp [effPlans, hplansLen]
        have heffGet : ∀ (i : Nat) (b : Block VReg), f.blocks[i]? = some b →
            effPlans[i]? = some (b, match findBlockPlanU64 b with
              | none => none
              | some sp => if sp.guards.any then (if guardIdx? == some i then some sp else none) else some sp) := by
          intro i b hb
          have hbl : f.blocks.toList[i]? = some b := by simpa using hb
          have hilt : i < plans.length := by rw [hplansLen]; exact (Array.getElem?_eq_some_iff.1 hb).1
          have hpi : plans[i]? = some (b, findBlockPlanU64 b) := by simp [plans, List.getElem?_map, hbl]
          simp only [effPlans, List.getElem?_map, List.getElem?_range hilt, hpi, Option.map_some, Option.some.injEq]
          cases findBlockPlanU64 b with
          | none => rfl
          | some sp => by_cases hng : sp.guards.any <;> by_cases hg : (guardIdx? == some i) <;> simp [hng, hg]
        have hpaOf : ∀ (i : Nat) (b : Block VReg) (sp? : Option PlanU64),
            effPlans[i]? = some (b, sp?) → planAvoidsU64 dead (b, sp?) = true := by
          intro i b sp? hget
          exact List.all_eq_true.1 hav (b, sp?) (List.mem_of_getElem? hget)
        have hdeadMem : ∀ (i : Nat) (b : Block VReg) (sp : PlanU64),
            effPlans[i]? = some (b, some sp) → ∀ d ∈ sp.dead, d ∈ dead := by
          intro i b sp hget d hd
          have hdb : d ∈ deadBase := List.mem_flatMap.2 ⟨(b, some sp), List.mem_of_getElem? hget, hd⟩
          dsimp only [dead]
          cases guardIdx? with
          | none => exact hdb
          | some _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hdb))))
        have hextractPlanAv : ∀ (b : Block VReg) (sp : PlanU64), planAvoidsU64 dead (b, some sp) = true →
            (∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ r ∈ sp.layout.dst.uses, r ∉ dead) ∧
            (sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead) ∧
            (sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead) ∧
            (sp.layout.src3Count ≠ 0 → ∀ r ∈ sp.layout.src3.uses, r ∉ dead) ∧
            (∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ u ∈ b.term.uses, u ∉ dead) ∧
            (∀ u ∈ b.term.edgeUses, u ∉ dead) := by
          intro b sp hpa
          simp only [planAvoidsU64, instsAvoid, termAvoids, Bool.and_eq_true, Bool.or_eq_true,
            beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
          refine ⟨
            fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.1.1.1.1.1 i hi u hu,
            fun r hr => by simpa [List.contains_iff_mem] using hpa.1.1.1.1.1.2 r hr,
            (fun hnz r hr => hpa.1.1.1.1.2.elim (fun h0 => absurd h0 hnz) (fun hsr => by simpa [List.contains_iff_mem] using hsr r hr)),
            (fun hnz r hr => hpa.1.1.1.2.elim (fun h0 => absurd h0 hnz) (fun hsr => by simpa [List.contains_iff_mem] using hsr r hr)),
            (fun hnz r hr => hpa.1.1.2.elim (fun h0 => absurd h0 hnz) (fun hsr => by simpa [List.contains_iff_mem] using hsr r hr)),
            fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1.2 i hi u hu,
            fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu),
            fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu)⟩
        cases hgi : guardIdx? with
        | none =>
            refine .opt rfl rfl rfl hnoVec hnonEmpty dead id rfl (fun _ _ => rfl) fun l b hb => ?_
            have heff := heffGet l b hb
            have hpa := hpaOf l b _ heff
            cases hfp : findBlockPlanU64 b with
            | none =>
                simp only [hfp] at heff hpa
                have hb' : ({ f with blocks := (effPlans.map (applyNoGuardU64 id)).toArray }.blocks)[l]? =
                    some (applyNoGuardU64 id (b, none)) := by simp [List.getElem?_map, heff]
                simp only [planAvoidsU64, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
                  List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                exact .same _ hb' rfl rfl rfl
                  (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu)
                  (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                  (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
            | some sp =>
                simp only [hfp, hgi] at heff hpa
                by_cases hng : sp.guards.any
                · simp only [hng, ↓reduceIte, beq_iff_eq, reduceCtorEq] at heff hpa
                  have hb' : ({ f with blocks := (effPlans.map (applyNoGuardU64 id)).toArray }.blocks)[l]? =
                      some (applyNoGuardU64 id (b, none)) := by simp [List.getElem?_map, heff]
                  simp only [planAvoidsU64, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
                    List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                  exact .same _ hb' rfl rfl rfl
                    (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu)
                    (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                    (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
                · have hngF : sp.guards.any = false := Bool.eq_false_iff.2 hng
                  simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heff hpa
                  have hb' : ({ f with blocks := (effPlans.map (applyNoGuardU64 id)).toArray }.blocks)[l]? =
                      some (applyNoGuardU64 id (b, some sp)) := by simp [List.getElem?_map, heff]
                  obtain ⟨hbody1, hlen, hval⟩ := findBlockPlanU64_spec hfp
                  obtain ⟨havP, havD, havS1, havS2, havS3, havS, havT, havE⟩ := hextractPlanAv b sp hpa
                  exact .noGuard _ sp hb' (by simp [applyNoGuardU64, hngF]) (by simp [applyNoGuardU64, hngF])
                    hbody1 (by simp [applyNoGuardU64, hngF]) hlen hngF hval
                    (hdeadMem l b sp heff) havP havD havS1 havS2 havS3 havS havT havE
        | some l0 =>
            let remap := shiftLabel l0
            let mkBlocks : Nat → List (Block VReg) := fun i =>
              match effPlans[i]? with
              | none => []
              | some (b, some sp) =>
                  if i == l0 && sp.guards.any then
                    [ { params := b.params, body := (sp.pfx ++ guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).toArray,
                        term := guardTermU64 sp.layout sp.guards t3 t5 (l0 + 1) (l0 + 2), cold := b.cold },
                      { params := [], body := (sp.vec.map Inst.vec).toArray,
                        term := .jmp { target := l0 + 3 }, cold := b.cold },
                      { params := [], body := sp.slice.toArray,
                        term := .jmp { target := l0 + 3 }, cold := true },
                      { params := [], body := sp.sfx.toArray,
                        term := mapTerm remap b.term, cold := b.cold } ]
                  else [applyNoGuardU64 remap (b, some sp)]
              | some (b, none) => [applyNoGuardU64 remap (b, none)]
            change FuncOptU64 f { f with blocks := ((List.range effPlans.length).flatMap mkBlocks).toArray }
            have hfind := List.findIdx?_eq_some_iff_getElem.1 hgi
            obtain ⟨hl0Lt, hl0Pred, _⟩ := hfind
            have hl0Fb : l0 < f.blocks.size := hplansLen ▸ hl0Lt
            have hb0Eq : f.blocks[l0]? = some (f.blocks[l0]'hl0Fb) := Array.getElem?_eq_getElem hl0Fb
            have hp0Eq : plans[l0]'hl0Lt = (f.blocks[l0]'hl0Fb, findBlockPlanU64 (f.blocks[l0]'hl0Fb)) := by
              simp [plans]
            rw [hp0Eq] at hl0Pred
            cases hfp0 : findBlockPlanU64 (f.blocks[l0]'hl0Fb) with
            | none => simp [hfp0] at hl0Pred
            | some sp0 =>
                simp only [hfp0] at hl0Pred
                have heff0 : effPlans[l0]? = some (f.blocks[l0]'hl0Fb, some sp0) := by
                  have h := heffGet l0 (f.blocks[l0]'hl0Fb) hb0Eq
                  simpa [hfp0, hl0Pred, hgi] using h
                have hAt : mkBlocks l0 =
                    [ { params := (f.blocks[l0]'hl0Fb).params,
                        body := (sp0.pfx ++ guardInstsU64 sp0.layout sp0.guards t1 t2 t3 t4 t5).toArray,
                        term := guardTermU64 sp0.layout sp0.guards t3 t5 (l0 + 1) (l0 + 2),
                        cold := (f.blocks[l0]'hl0Fb).cold },
                      { params := [], body := (sp0.vec.map Inst.vec).toArray,
                        term := .jmp { target := l0 + 3 }, cold := (f.blocks[l0]'hl0Fb).cold },
                      { params := [], body := sp0.slice.toArray,
                        term := .jmp { target := l0 + 3 }, cold := true },
                      { params := [], body := sp0.sfx.toArray,
                        term := mapTerm remap (f.blocks[l0]'hl0Fb).term,
                        cold := (f.blocks[l0]'hl0Fb).cold } ] := by
                  simp [mkBlocks, heff0, hl0Pred]
                have hOther : ∀ i < effPlans.length, i ≠ l0 → ∃ x, mkBlocks i = [x] := by
                  intro i hi hne
                  have hi' : i < f.blocks.size := heffLen ▸ hi
                  have hbi : f.blocks[i]? = some (f.blocks[i]'hi') := Array.getElem?_eq_getElem hi'
                  have heffi := heffGet i (f.blocks[i]'hi') hbi
                  have hbe : (i == l0) = false := beq_false_of_ne hne
                  cases hfp : findBlockPlanU64 (f.blocks[i]'hi') with
                  | none =>
                      simp only [hfp] at heffi
                      exact ⟨applyNoGuardU64 remap (f.blocks[i]'hi', none), by simp [mkBlocks, heffi]⟩
                  | some sp =>
                      simp only [hfp] at heffi
                      by_cases hng : sp.guards.any
                      · have hgiNe : (guardIdx? == some i) = false := by rw [hgi]; simp [Ne.symm hne]
                        simp only [hng, ↓reduceIte, hgiNe, Bool.false_eq_true] at heffi
                        exact ⟨applyNoGuardU64 remap (f.blocks[i]'hi', none), by simp [mkBlocks, heffi]⟩
                      · have hngF : sp.guards.any = false := Bool.eq_false_iff.2 hng
                        simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heffi
                        exact ⟨applyNoGuardU64 remap (f.blocks[i]'hi', some sp), by simp [mkBlocks, heffi, hngF]⟩
                obtain ⟨hG, hF, hS, hJ, hBefore, hAfter⟩ :=
                  flatMap_split_at effPlans.length l0 (heffLen.symm ▸ hl0Fb) mkBlocks _ _ _ _ hAt hOther
                refine .opt rfl rfl rfl hnoVec hnonEmpty dead remap (shiftLabel_zero l0) (shiftLabel_le_iff l0) fun l b hb => ?_
                have heff := heffGet l b hb
                have hpa := hpaOf l b _ heff
                by_cases hll0 : l = l0
                · subst hll0
                  rw [hb0Eq] at hb; cases hb
                  simp only [hfp0, hl0Pred, ↓reduceIte, hgi, beq_self_eq_true] at heff hpa
                  obtain ⟨hbody1, hlen, hval⟩ := findBlockPlanU64_spec hfp0
                  obtain ⟨havP, havD, havS1, havS2, havS3, havS, havT, havE⟩ := hextractPlanAv _ sp0 hpa
                  exact .guarded sp0 t1 t2 t3 t4 t5
                    { params := (f.blocks[l]'hl0Fb).params,
                      body := (sp0.pfx ++ guardInstsU64 sp0.layout sp0.guards t1 t2 t3 t4 t5).toArray,
                      term := guardTermU64 sp0.layout sp0.guards t3 t5 (l + 1) (l + 2),
                      cold := (f.blocks[l]'hl0Fb).cold }
                    { params := [], body := (sp0.vec.map Inst.vec).toArray,
                      term := .jmp { target := l + 3 }, cold := (f.blocks[l]'hl0Fb).cold }
                    { params := [], body := sp0.slice.toArray,
                      term := .jmp { target := l + 3 }, cold := true }
                    { params := [], body := sp0.sfx.toArray,
                      term := mapTerm remap (f.blocks[l]'hl0Fb).term,
                      cold := (f.blocks[l]'hl0Fb).cold }
                    (by simp [remap, shiftLabel]) (shiftLabel_le_join_iff l)
                    (by rw [← Array.getElem?_toList]; exact hG)
                    (by rw [← Array.getElem?_toList]; exact hF)
                    (by rw [← Array.getElem?_toList]; exact hS)
                    (by rw [← Array.getElem?_toList]; exact hJ)
                    rfl rfl rfl rfl hbody1 rfl rfl rfl rfl
                    rfl rfl rfl rfl hlen hl0Pred hval (hdeadMem l _ sp0 heff)
                    (by simp [dead, hgi]) (by simp [dead, hgi]) (by simp [dead, hgi])
                    (by simp [dead, hgi]) (by simp [dead, hgi])
                    (show maxV + 1 ≠ maxV + 2 by omega) (show maxV + 1 ≠ maxV + 3 by omega)
                    (show maxV + 1 ≠ maxV + 4 by omega) (show maxV + 1 ≠ maxV + 5 by omega)
                    (show maxV + 2 ≠ maxV + 5 by omega) (show maxV + 3 ≠ maxV + 5 by omega)
                    (show maxV + 4 ≠ maxV + 5 by omega)
                    havP havD havS1 havS2 havS3 havS havT havE
                · have hblt : l < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
                  have hmk : ∀ x, mkBlocks l = [x] →
                      ({ f with blocks := ((List.range effPlans.length).flatMap mkBlocks).toArray }.blocks)[remap l]? = some x := by
                    intro x hx
                    rw [← Array.getElem?_toList]
                    change ((List.range effPlans.length).flatMap mkBlocks)[shiftLabel l0 l]? = some x
                    unfold shiftLabel
                    by_cases hle : l ≤ l0
                    · simp only [hle, ↓reduceIte]
                      exact hBefore l (Nat.lt_of_le_of_ne hle hll0) x hx
                    · simp only [hle, ↓reduceIte]
                      exact hAfter l (Nat.lt_of_not_le hle) (heffLen.symm ▸ hblt) x hx
                  cases hfp : findBlockPlanU64 b with
                  | none =>
                      simp only [hfp] at heff hpa
                      have hb' := hmk (applyNoGuardU64 remap (b, none)) (by simp [mkBlocks, heff])
                      simp only [planAvoidsU64, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
                        List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                      exact .same _ hb' rfl rfl rfl
                        (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu)
                        (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                        (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
                  | some sp =>
                      simp only [hfp] at heff hpa
                      by_cases hng : sp.guards.any
                      · have hgiNe : (guardIdx? == some l) = false := by rw [hgi]; simp [Ne.symm hll0]
                        simp only [hng, ↓reduceIte, hgiNe, Bool.false_eq_true] at heff hpa
                        have hb' := hmk (applyNoGuardU64 remap (b, none)) (by simp [mkBlocks, heff])
                        simp only [planAvoidsU64, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
                          List.all_eq_true, Bool.not_eq_true', List.mem_append] at hpa
                        exact .same _ hb' rfl rfl rfl
                          (fun i hi u hu => by simpa [List.contains_iff_mem] using hpa.1 i hi u hu)
                          (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inl hu))
                          (fun u hu => by simpa [List.contains_iff_mem] using hpa.2 u (.inr hu))
                      · have hngF : sp.guards.any = false := Bool.eq_false_iff.2 hng
                        simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heff hpa
                        have hb' := hmk (applyNoGuardU64 remap (b, some sp)) (by simp [mkBlocks, heff, hngF])
                        obtain ⟨hbody1, hlen, hval⟩ := findBlockPlanU64_spec hfp
                        obtain ⟨havP, havD, havS1, havS2, havS3, havS, havT, havE⟩ := hextractPlanAv b sp hpa
                        exact .noGuard _ sp hb' (by simp [applyNoGuardU64, hngF]) (by simp [applyNoGuardU64, hngF])
                          hbody1 (by simp [applyNoGuardU64, hngF]) hlen hngF hval
                          (hdeadMem l b sp heff) havP havD havS1 havS2 havS3 havS havT havE
      · simp only [hav, Bool.not_false, ↓reduceIte]
        exact .same rfl

/-! ### `FrameRel`, `StackRel`, `StateRel`, and `LockStep` simulation -/

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem ListRel.imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (f : ∀ a b, R a b → S a b) : ListRel S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (f _ _ hab) ih

private def XmmSync (q : VProgram) (fn : FunId) (xmms₁ xmms₂ : X86.Xmms) : Prop :=
  (q.funcs[fn]?.map funcHasVec == some true) = true → xmms₁ = xmms₂

private structure GuardedBlkU64 (dead : List VReg) (remap : Label → Label) (f' : Func VReg) (l : Label)
    (b : Block VReg) (sp : PlanU64) (t1 t2 t3 t4 t5 : VReg) (bGuard bFast bSlow bJoin : Block VReg) : Prop where
  hr0 : remap l = l
  hrJ : ∀ t, decide (remap t ≤ l + 3) = decide (t ≤ l)
  hG : f'.blocks[l]? = some bGuard
  hF : f'.blocks[l + 1]? = some bFast
  hS : f'.blocks[l + 2]? = some bSlow
  hJ : f'.blocks[l + 3]? = some bJoin
  hpG : bGuard.params = b.params
  hpF : bFast.params = []
  hpS : bSlow.params = []
  hpJ : bJoin.params = []
  h1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx
  h2G : bGuard.body.toList = sp.pfx ++ guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5
  h2F : bFast.body.toList = sp.vec.map Inst.vec
  h2S : bSlow.body.toList = sp.slice
  h2J : bJoin.body.toList = sp.sfx
  htG : bGuard.term = guardTermU64 sp.layout sp.guards t3 t5 (l + 1) (l + 2)
  htF : bFast.term = .jmp { target := l + 3 }
  htS : bSlow.term = .jmp { target := l + 3 }
  htJ : bJoin.term = mapTerm remap b.term
  hlen : 2 ≤ sp.slice.length
  hga : sp.guards.any = true
  hval : validateU64Slice sp.layout sp.slice sp.vec sp.dead = some sp.guards
  hds : ∀ d ∈ sp.dead, d ∈ dead
  ht1 : t1 ∈ dead
  ht2 : t2 ∈ dead
  ht3 : t3 ∈ dead
  ht4 : t4 ∈ dead
  ht5 : t5 ∈ dead
  ht12 : t1 ≠ t2
  ht13 : t1 ≠ t3
  ht14 : t1 ≠ t4
  ht15 : t1 ≠ t5
  ht25 : t2 ≠ t5
  ht35 : t3 ≠ t5
  ht45 : t4 ≠ t5
  havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead
  havD : ∀ r ∈ sp.layout.dst.uses, r ∉ dead
  havS1 : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead
  havS2 : sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead
  havS3 : sp.layout.src3Count ≠ 0 → ∀ r ∈ sp.layout.src3.uses, r ∉ dead
  havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead
  havT : ∀ u ∈ b.term.uses, u ∉ dead
  havE : ∀ u ∈ b.term.edgeUses, u ∉ dead

private def FrameRel (q : VProgram) (isTop : Bool) (mem₁ mem₂ : Memory) (ctx : Word)
    (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.dsts = fr.dsts ∧
  ∃ (f f' : Func VReg), q.funcs[fr.fn]? = some f ∧ (optProgram q).funcs[fr'.fn]? = some f' ∧
    ((f' = f ∧ fr' = fr ∧ (isTop = true → mem₁ = mem₂)) ∨
     (∃ (_ : funcHasVec f = false) (dead : List VReg) (remap : Label → Label)
        (_ : remap 0 = 0) (_ : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k))
        (_ : ∀ l b, f.blocks[l]? = some b → BlockOptU64 dead remap f' l b)
        (b : Block VReg),
        f.blocks[fr.label]? = some b ∧
        ((∃ (b' : Block VReg), f'.blocks[remap fr.label]? = some b' ∧ fr'.label = remap fr.label ∧
            b'.params = b.params ∧ b'.body = b.body ∧ b'.term = mapTerm remap b.term ∧
            (∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ u ∈ b.term.uses, u ∉ dead) ∧ (∀ u ∈ b.term.edgeUses, u ∉ dead) ∧
            fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
         (∃ (b' : Block VReg) (sp : PlanU64), f'.blocks[remap fr.label]? = some b' ∧ fr'.label = remap fr.label ∧
            b'.params = b.params ∧ b'.term = mapTerm remap b.term ∧
            b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
            b'.body.toList = sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx ∧
            2 ≤ sp.slice.length ∧
            sp.guards.any = false ∧
            validateU64Slice sp.layout sp.slice sp.vec sp.dead = some sp.guards ∧
            (∀ d ∈ sp.dead, d ∈ dead) ∧
            (∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ r ∈ sp.layout.dst.uses, r ∉ dead) ∧
            (sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead) ∧
            (sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead) ∧
            (sp.layout.src3Count ≠ 0 → ∀ r ∈ sp.layout.src3.uses, r ∉ dead) ∧
            (∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ u ∈ b.term.uses, u ∉ dead) ∧ (∀ u ∈ b.term.edgeUses, u ∉ dead) ∧
            (((isTop = true → fr.pos < sp.pfx.length) ∧ fr.pos ≤ sp.pfx.length ∧
              fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
             (isTop = true ∧ sp.pfx.length ≤ fr.pos ∧ fr.pos < sp.pfx.length + sp.slice.length ∧
              fr'.pos = sp.pfx.length ∧
              ∃ (ρ₀ : Env), EnvEq dead ρ₀ fr'.env ∧
                execSeq ρ₀ mem₂ ctx (sp.slice.take (fr.pos - sp.pfx.length)) = some (fr.env, mem₁)) ∨
             (sp.pfx.length + sp.slice.length ≤ fr.pos ∧
              fr'.pos = fr.pos - sp.slice.length + sp.vec.length ∧
              EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)))) ∨
         (∃ (sp : PlanU64) (t1 t2 t3 t4 t5 : VReg) (bGuard bFast bSlow bJoin : Block VReg),
            GuardedBlkU64 dead remap f' fr.label b sp t1 t2 t3 t4 t5 bGuard bFast bSlow bJoin ∧
            (((isTop = true → fr.pos < sp.pfx.length) ∧ fr.pos ≤ sp.pfx.length ∧
              fr'.label = fr.label ∧ fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
             (isTop = true ∧ sp.pfx.length ≤ fr.pos ∧ fr.pos < sp.pfx.length + sp.slice.length ∧
              fr'.label = fr.label ∧ fr'.pos = sp.pfx.length ∧
              ∃ (ρ₀ : Env), EnvEq dead ρ₀ fr'.env ∧
                execSeq ρ₀ mem₂ ctx (sp.slice.take (fr.pos - sp.pfx.length)) = some (fr.env, mem₁)) ∨
             (sp.pfx.length + sp.slice.length ≤ fr.pos ∧
              fr'.label = fr.label + 3 ∧ fr'.pos = fr.pos - (sp.pfx.length + sp.slice.length) ∧
              EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)))))))

private def StackRel (q : VProgram) (mem₁ mem₂ : Memory) (ctx : Word) : List Frame → List Frame → Prop
  | [], [] => True
  | fr :: rest, fr' :: rest' =>
      FrameRel q true mem₁ mem₂ ctx fr fr' ∧ ListRel (FrameRel q false mem₁ mem₂ ctx) rest rest'
  | _, _ => False

private def StateRel (q : VProgram) (s₁ s₂ : Xv.State) : Prop :=
  s₂.ctx = s₁.ctx ∧ s₂.xmms.size = 16 ∧
  (match s₁.stack with
   | [] => s₂.stack = [] ∧ s₁.mem = s₂.mem
   | fr :: _ => XmmSync q fr.fn s₁.xmms s₂.xmms) ∧
  StackRel q s₁.mem s₂.mem s₁.ctx s₁.stack s₂.stack

private theorem frameRel_false_mem_irrel {q : VProgram} {m1 m2 m1' m2' : Memory} {ctx : Word}
    {fr fr' : Frame} (h : FrameRel q false m1 m2 ctx fr fr') :
    FrameRel q false m1' m2' ctx fr fr' := by
  obtain ⟨hfn, hd, f, f', hfq, hfq', hcases⟩ := h
  refine ⟨hfn, hd, f, f', hfq, hfq', ?_⟩
  rcases hcases with ⟨heq, hfr, _⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
  · exact .inl ⟨heq, hfr, fun hc => by cases hc⟩
  · refine .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, ?_⟩
    rcases hbcase with ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, _⟩ |
      ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE, hpos⟩ |
      ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb, hpos⟩
    · exact .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, fun hc => by cases hc⟩
    · refine .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE, ?_⟩)
      rcases hpos with ⟨_, hle, h2', h3', _⟩ | ⟨hc, _⟩ | ⟨h1', h2', h3', _⟩
      · exact .inl ⟨(fun hc => nomatch hc), hle, h2', h3', (fun hc => nomatch hc)⟩
      · cases hc
      · exact .inr (.inr ⟨h1', h2', h3', (fun hc => nomatch hc)⟩)
    · refine .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb, ?_⟩)
      rcases hpos with ⟨_, hle, hl', hp', he', _⟩ | ⟨hc, _⟩ | ⟨h1', hl', hp', he', _⟩
      · exact .inl ⟨(fun hc => nomatch hc), hle, hl', hp', he', (fun hc => nomatch hc)⟩
      · cases hc
      · exact .inr (.inr ⟨h1', hl', hp', he', (fun hc => nomatch hc)⟩)

private theorem stackRel_false_mem_irrel {q : VProgram} {m1 m2 m1' m2' : Memory} {ctx : Word}
    {rest rest' : List Frame} (h : ListRel (FrameRel q false m1 m2 ctx) rest rest') :
    ListRel (FrameRel q false m1' m2' ctx) rest rest' :=
  h.imp fun _ _ hfr => frameRel_false_mem_irrel hfr

private theorem enter_block_frameRel {q : VProgram} {mem : Memory} {ctx : Word}
    {f f' : Func VReg} {fn : FunId} {l : Label} {b : Block VReg} {ρ σ : Env} {dsts : List VReg}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptU64 dead remap f' l b}
    (hfq : q.funcs[fn]? = some f) (hfq' : (optProgram q).funcs[fn]? = some f')
    (hb : f.blocks[l]? = some b) (henv : EnvEq dead ρ σ) :
    FrameRel q true mem mem ctx { fn, label := l, pos := 0, env := ρ, dsts }
      { fn, label := remap l, pos := 0, env := σ, dsts } := by
  refine ⟨rfl, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, ?_⟩⟩
  cases hblks l b hb with
  | same b' hb' hpar hbody hterm havB havT havE =>
      exact .inl ⟨b', hb', rfl, hpar, hbody, hterm, havB, havT, havE, rfl, henv, fun _ => rfl⟩
  | noGuard b' sp hb' hpar hterm h1 h2 hlen hng hval hds havP havD havS1 havS2 havS3 havS havT havE =>
      refine .inr (.inl ⟨b', sp, hb', rfl, hpar, hterm, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE, ?_⟩)
      by_cases hp0 : 0 < sp.pfx.length
      · exact .inl ⟨fun _ => hp0, Nat.zero_le _, rfl, henv, fun _ => rfl⟩
      · have hpz : sp.pfx.length = 0 := by omega
        exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ρ, henv, by simp⟩)
  | guarded sp t1 t2 t3 t4 t5 bG bF bS bJ hr0 hrJ hG hF hS hJ hpG hpF hpS hpJ h1 h2G h2F h2S h2J
      htG htF htS htJ hlen hga hval hds ht1 ht2 ht3 ht4 ht5 ht12 ht13 ht14 ht15 ht25 ht35 ht45
      havP havD havS1 havS2 havS3 havS havT havE =>
      refine .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ,
        ⟨hr0, hrJ, hG, hF, hS, hJ, hpG, hpF, hpS, hpJ,
         h1, h2G, h2F, h2S, h2J, htG, htF, htS, htJ, hlen, hga, hval, hds,
         ht1, ht2, ht3, ht4, ht5, ht12, ht13, ht14, ht15, ht25, ht35, ht45,
         havP, havD, havS1, havS2, havS3, havS, havT, havE⟩, ?_⟩)
      by_cases hp0 : 0 < sp.pfx.length
      · exact .inl ⟨fun _ => hp0, Nat.zero_le _, hr0, rfl, henv, fun _ => rfl⟩
      · have hpz : sp.pfx.length = 0 := by omega
        exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, hr0, by dsimp only; omega, ρ, henv, by simp⟩)

private theorem enter_rel {q : VProgram} (mem : Memory) (ctx : Word) {g : FunId} {vals : List Word} {fr : Frame}
    (he : Xv.enter q g vals = some fr) :
    Xv.enter (optProgram q) g vals = some fr ∧ FrameRel q true mem mem ctx fr fr := by
  simp only [Xv.enter, bind, Option.bind_eq_some_iff, Option.some.injEq] at he
  obtain ⟨f, hfq, ρ, hbp, rfl⟩ := he
  have hfq' : (optProgram q).funcs[g]? = some (optFunc f) := by
    simp only [optProgram] at *
    have hl : g < q.funcs.size := (Array.getElem?_eq_some_iff.1 hfq).1
    have hfEq : q.funcs[g]'hl = f := (Array.getElem?_eq_some_iff.1 hfq).2
    have hlt : g < (q.funcs.toList.map optFunc).toArray.size := by simpa using hl
    rw [Array.getElem?_eq_getElem hlt]; simp [hfEq]
  cases hfopt : funcOptU64_of_optFunc f with
  | same hsame =>
      have hpar : (optFunc f).params = f.params := by rw [hsame]
      refine ⟨by simp [Xv.enter, hfq', hpar, hbp],
        ⟨rfl, rfl, f, optFunc f, hfq, hfq', .inl ⟨hsame, rfl, fun _ => rfl⟩⟩⟩
  | opt hpar _ _ hnv hne dead remap hz hmo hblks =>
      refine ⟨by simp [Xv.enter, hfq', hpar, hbp], ?_⟩
      have hb0 : f.blocks[0]? = some (f.blocks[0]'hne) := Array.getElem?_eq_getElem hne
      have hfr := enter_block_frameRel (q := q) (mem := mem) (ctx := ctx)
        (fn := g) (l := 0) (b := f.blocks[0]'hne) (ρ := ρ) (σ := ρ) (dsts := [])
        (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo) (hblks := hblks)
        hfq hfq' hb0 (EnvEq.refl dead ρ)
      simpa [hz] using hfr

private theorem readAll_congr {D : List VReg} {ρ σ : Env} (heq : EnvEq D ρ σ) {vs : List VReg}
    (hav : ∀ u ∈ vs, u ∉ D) : readAll ρ vs = readAll σ vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [readAll, List.mapM_cons, heq v (hav v List.mem_cons_self)]
      cases σ[v]? with
      | none => rfl
      | some w =>
          change (readAll ρ vs).bind (fun rest => some (w :: rest)) =
                 (readAll σ vs).bind (fun rest => some (w :: rest))
          rw [ih fun u hu => hav u (List.mem_cons_of_mem _ hu)]

private theorem bindParams_congr {D : List VReg} {ρ σ ρ' : Env} {ps : List VReg} {vals : List Word}
    (heq : EnvEq D ρ σ) (hb : Lir.bindParams ρ ps vals = some ρ') :
    ∃ σ', Lir.bindParams σ ps vals = some σ' ∧ EnvEq D ρ' σ' := by
  induction ps generalizing ρ σ vals with
  | nil =>
      cases vals with
      | nil => simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb; exact ⟨σ, rfl, heq⟩
      | cons _ _ => simp [Lir.bindParams] at hb
  | cons p ps ih =>
      cases vals with
      | nil => simp [Lir.bindParams] at hb
      | cons v vs => exact ih (heq.insert p v) hb

private theorem resume_caller_rel {q : VProgram} {m0 m0' mem : Memory} {ctx : Word}
    {c c' : Frame} {vals : List Word} {ρ : Env}
    (hc : FrameRel q false m0 m0' ctx c c')
    (hbp : Lir.bindParams c.env c.dsts vals = some ρ) :
    ∃ σ, Lir.bindParams c'.env c'.dsts vals = some σ ∧
      FrameRel q true mem mem ctx { c with env := ρ, dsts := [] } { c' with env := σ, dsts := [] } := by
  obtain ⟨hfn, hd, f, f', hfq, hfq', hcases⟩ := hc
  rcases hcases with ⟨hfeq, rfl, _⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
  · exact ⟨ρ, hbp, rfl, rfl, f, f', hfq, hfq', .inl ⟨hfeq, rfl, fun _ => rfl⟩⟩
  · rcases hbcase with ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, _⟩ |
      ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE, hpos⟩ |
      ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb, hpos⟩
    · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
      exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
        .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
          .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv', fun _ => rfl⟩⟩⟩
    · rcases hpos with ⟨_, hle, hposEq, henv, _⟩ | ⟨hc, _⟩ | ⟨hge, hposEq, henv, _⟩
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        refine ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE, ?_⟩)⟩⟩
        by_cases hlt : c.pos < sp.pfx.length
        · exact .inl ⟨fun _ => hlt, hle, hposEq, henv', fun _ => rfl⟩
        · have heqP : c.pos = sp.pfx.length := by omega
          exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ρ, henv', by simp [heqP]⟩)
      · cases hc
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE,
              .inr (.inr ⟨hge, hposEq, henv', fun _ => rfl⟩)⟩)⟩⟩
    · have hlen := hgb.hlen
      rcases hpos with ⟨_, hle, hl', hposEq, henv, _⟩ | ⟨hc, _⟩ | ⟨hge, hl', hposEq, henv, _⟩
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        refine ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb, ?_⟩)⟩⟩
        by_cases hlt : c.pos < sp.pfx.length
        · exact .inl ⟨fun _ => hlt, hle, hl', hposEq, henv', fun _ => rfl⟩
        · have heqP : c.pos = sp.pfx.length := by omega
          exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, hl', by dsimp only; omega, ρ, henv', by simp [heqP]⟩)
      · cases hc
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb,
              .inr (.inr ⟨hge, hl', hposEq, henv', fun _ => rfl⟩)⟩)⟩⟩

private theorem takeEdge_same {q : VProgram} {f f' : Func VReg} {s₁ s₂ s₁' : Xv.State}
    {fr : Frame} {rest rest' : List Frame} {ρ : Env} {e : Edge VReg} {c : Bool}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr.fn]? = some f') (hfeq : f' = f)
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₂.mem = s₁.mem) (hxmSz : s₂.xmms.size = 16)
    (hxm : XmmSync q fr.fn s₁.xmms s₂.xmms)
    (hrest : ListRel (FrameRel q false s₁.mem s₂.mem s₁.ctx) rest rest')
    (hte : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' c) :
    ∃ s₂', Xv.takeEdge f' s₂ fr rest' ρ e = .next s₂' c ∧ StateRel q s₁' s₂' := by
  subst f'
  unfold Xv.takeEdge at hte ⊢
  cases hr : readAll ρ e.args with
  | none => simp [hr] at hte
  | some vals =>
      cases htb : f.blocks[e.target]? with
      | none => simp [hr, htb] at hte
      | some tb =>
          simp only [hr, htb] at hte ⊢
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hte
          | some ρ' =>
              simp only [hbp, Sem.Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              exact ⟨_, rfl, hctx, hxmSz, hxm,
                ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => hmem.symm⟩⟩, hrest⟩

private theorem takeEdge_opt {q : VProgram} {f f' : Func VReg} {mem : Memory} {ctx : Word}
    {xmms₁ xmms₂ : X86.Xmms} {fr fr' : Frame} {rest rest' : List Frame} {ρ σ : Env}
    {e : Edge VReg} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptU64 dead remap f' l b}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hfn : fr'.fn = fr.fn) (hd : fr'.dsts = fr.dsts) (hxmSz : xmms₂.size = 16)
    (henv : EnvEq dead ρ σ) (havE : ∀ u ∈ e.args, u ∉ dead)
    (hclk : decide (remap e.target ≤ fr'.label) = decide (e.target ≤ fr.label))
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hte : Xv.takeEdge f { mem, ctx, xmms := xmms₁, stack := fr :: rest } fr rest ρ e = .next s₁' c) :
    ∃ s₂', Xv.takeEdge f' { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } fr' rest' σ (mapEdge remap e) = .next s₂' c ∧
      StateRel q s₁' s₂' := by
  unfold Xv.takeEdge at hte ⊢
  cases hr : readAll ρ e.args with
  | none => simp [hr] at hte
  | some vals =>
      have hr' : readAll σ e.args = some vals :=
        (readAll_congr henv havE).symm.trans hr
      cases htb : f.blocks[e.target]? with
      | none => simp [hr, htb] at hte
      | some tb =>
          simp only [hr, htb] at hte
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hte
          | some ρ' =>
              simp only [hbp, Sem.Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              have htb' : ∃ tb', f'.blocks[remap e.target]? = some tb' ∧ tb'.params = tb.params := by
                cases hblks e.target tb htb with
                | same b' hb' hpar _ _ _ _ _ => exact ⟨b', hb', hpar⟩
                | noGuard b' _ hb' hpar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨b', hb', hpar⟩
                | guarded _ _ _ _ _ _ bG _ _ _ hr0 _ hG _ _ _ hpG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                    exact ⟨bG, hr0.symm ▸ hG, hpG⟩
              obtain ⟨tb', htb'', hparEq⟩ := htb'
              obtain ⟨σ', hbp', henv'⟩ := bindParams_congr henv hbp
              have hte' : Xv.takeEdge f' { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } fr' rest' σ (mapEdge remap e) =
                  .next { mem, ctx, xmms := xmms₂, stack := { fr' with label := remap e.target, pos := 0, env := σ' } :: rest' }
                    (decide (e.target ≤ fr.label)) := by
                unfold Xv.takeEdge
                dsimp only [mapEdge]
                rw [hr', htb'']; dsimp only; rw [hparEq, hbp']; dsimp only
                congr 1
              have hfr' : FrameRel q true mem mem ctx
                  { fr with label := e.target, pos := 0, env := ρ' }
                  { fr' with label := remap e.target, pos := 0, env := σ' } := by
                rcases fr with ⟨fn1, l1, p1, e1, d1⟩
                rcases fr' with ⟨fn2, l2, p2, e2, d2⟩
                simp only at hfn hd hfq hfq' ⊢
                subst fn2; subst d2
                exact enter_block_frameRel (q := q) (mem := mem) (ctx := ctx)
                  (fn := fn1) (l := e.target) (b := tb) (ρ := ρ') (σ := σ') (dsts := d1)
                  (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo) (hblks := hblks)
                  hfq hfq' htb henv'
              refine ⟨_, hte', rfl, hxmSz, ?_, hfr', hrest⟩
              intro hhv; simp [hfq, hnv] at hhv

private theorem takeEdge_ne_final (f : Func VReg) (s : Xv.State) (fr : Frame) (rest : List Frame) (ρ : Env) (e : Edge VReg) :
    (∀ v, Xv.takeEdge f s fr rest ρ e ≠ .done v) ∧
    (∀ c, Xv.takeEdge f s fr rest ρ e ≠ .fail c) ∧
    Xv.takeEdge f s fr rest ρ e ≠ .trap := by
  unfold Xv.takeEdge
  cases readAll ρ e.args with
  | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  | some vals =>
      cases f.blocks[e.target]? with
      | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | some tb =>
          dsimp only
          cases Lir.bindParams ρ tb.params vals with
          | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
          | some _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩

private theorem step_notLt_final_term {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hnotLt : ¬ fr.pos < b.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .done v →
      ∃ vs vals, b.term = .ret vs ∧ readAll fr.env vs = some vals ∧ rest = [] ∧ v = (vals, mem)) ∧
    (∀ code, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .fail code → b.term = .fail code) ∧
    (Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .trap → b.term = .trap) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).1 v)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).1 v)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp only [Sem.Step.done.injEq] at hs; exact ⟨vs, vals, rfl, hr, rfl, hs.symm⟩
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail _ => simp [ht] at hs
    | trap => simp [ht] at hs
  · intro code hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).2.1 code)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).2.1 code)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp at hs
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail c => simp only [ht, Sem.Step.fail.injEq] at hs; exact congrArg Term.fail hs
    | trap => simp [ht] at hs
  · intro hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).2.2)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).2.2)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp at hs
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail _ => simp [ht] at hs
    | trap => rfl

private theorem step_lt_ne_final {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hlt : fr.pos < b.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .done v) ∧
    (∀ code, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .fail code) ∧
    (Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .trap) := by
  have hopt : ∀ (x : Option (Env × X86.Xmms × Memory)),
      (∀ (v : List Word × Memory), (match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .done v) ∧
      (∀ (c : Sem.Resource), (match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .fail c) ∧
      ((match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .trap) := by
    intro x; cases x with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
    | some r => rcases r with ⟨_, _, _⟩; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  by_cases hcall : ∃ g args dsts, b.body[fr.pos]'hlt = .call g args dsts
  · obtain ⟨g, args, dsts, hi⟩ := hcall
    unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi]
    cases hr : readAll fr.env args with
    | none =>
        simp only [bind, Option.bind_none]
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
    | some vals =>
        simp only [bind, Option.bind_some]
        cases Xv.enter q g vals <;>
          exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  · have hnc : ∀ g args dsts, b.body[fr.pos]'hlt ≠ .call g args dsts := fun g args dsts h => hcall ⟨g, args, dsts, h⟩
    rw [step_noncall_eq hf hb hlt hnc]
    exact hopt _

private theorem term_step_opt {q : VProgram} {f f' : Func VReg} {b b' : Block VReg}
    {mem : Memory} {ctx : Word} {xmms₁ xmms₂ : X86.Xmms}
    {fr fr' : Frame} {rest rest' : List Frame} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptU64 dead remap f' l b}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hfn : fr'.fn = fr.fn) (hd : fr'.dsts = fr.dsts) (hxmSz : xmms₂.size = 16)
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
    (hterm : b'.term = mapTerm remap b.term)
    (havT : ∀ u ∈ b.term.uses, u ∉ dead) (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
    (henv : EnvEq dead fr.env fr'.env)
    (hclk : ∀ t, decide (remap t ≤ fr'.label) = decide (t ≤ fr.label))
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hs : Xv.step q { mem, ctx, xmms := xmms₁, stack := fr :: rest } = .next s₁' c) :
    ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } c.toNat s₂' ∧
      StateRel q s₁' s₂' := by
  unfold Xv.step at hs; simp only [hfq, hb, hnotLt, ↓reduceDIte] at hs
  cases ht : b.term with
  | jmp e =>
      simp only [ht] at hs
      have havEdge : ∀ u ∈ e.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
      obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
        hfq hfq' hfn hd hxmSz henv havEdge (hclk e.target) hrest hs
      refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
      unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm]; exact hte'
  | jcc p pargs defs cond t e =>
      simp only [ht] at hs
      cases hj : execJcc p pargs defs cond fr.env mem ctx with
      | none => simp [hj] at hs
      | some res =>
          rcases res with ⟨ρ₁, mem₁', taken⟩
          simp only [hj] at hs
          have havP : ∀ u ∈ (Term.jcc p pargs defs cond ⟨0, []⟩ ⟨0, []⟩).uses, u ∉ dead := fun u hu =>
            havT u (by simpa [ht, Term.uses] using hu)
          obtain ⟨σ₁, hj', henv'⟩ := execJcc_congr henv havP hj
          cases taken with
          | true =>
              simp only [↓reduceIte] at hs
              have havEdge : ∀ u ∈ t.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
              obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
                hfq hfq' hfn hd hxmSz henv' havEdge (hclk t.target)
                (stackRel_false_mem_irrel hrest) hs
              refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
              unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm, hj', ↓reduceIte]; exact hte'
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              have havEdge : ∀ u ∈ e.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
              obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
                hfq hfq' hfn hd hxmSz henv' havEdge (hclk e.target)
                (stackRel_false_mem_irrel hrest) hs
              refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
              unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm, hj', Bool.false_eq_true, ↓reduceIte]; exact hte'
  | ret vs =>
      simp only [ht] at hs
      cases hr : readAll fr.env vs with
      | none => simp [hr] at hs
      | some vals =>
          have hr' : readAll fr'.env vs = some vals :=
            (readAll_congr henv fun u hu => havT u (by simp [ht, Term.uses, hu])).symm.trans hr
          simp only [hr] at hs
          cases rest with
          | nil => simp at hs
          | cons cl rs =>
              cases rest' with
              | nil => cases hrest
              | cons cl' rs' =>
                  cases hrest with
                  | cons hcl hrs =>
                      cases hbp : Lir.bindParams cl.env cl.dsts vals with
                      | none => simp [hbp] at hs
                      | some ρc =>
                          simp only [hbp, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨σc, hbp', hcl'⟩ := resume_caller_rel (mem := mem) hcl hbp
                          refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := { cl' with env := σc, dsts := [] } :: rs' },
                            Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcl', hrs⟩
                          unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr', hbp']
  | tail g args =>
      simp only [ht] at hs
      cases hr : readAll fr.env args with
      | none => simp [hr] at hs
      | some vals =>
          have hr' : readAll fr'.env args = some vals :=
            (readAll_congr henv fun u hu => havT u (by simp [ht, Term.uses, hu])).symm.trans hr
          simp only [hr, bind, Option.bind_some] at hs
          cases he : Xv.enter q g vals with
          | none => simp [he] at hs
          | some callee =>
              simp only [he, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              obtain ⟨he', hcal⟩ := enter_rel mem ctx he
              refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := callee :: rest' },
                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal, hrest⟩
              unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr', he']
  | fail _ => simp [ht] at hs
  | trap => simp [ht] at hs

private theorem inst_step_opt {q : VProgram} {f f' : Func VReg} {b b' : Block VReg}
    {mem : Memory} {ctx : Word} {xmms₁ xmms₂ : X86.Xmms}
    {fr fr' : Frame} {rest rest' : List Frame} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hlt : fr.pos < b.body.size) (hlt' : fr'.pos < b'.body.size)
    (hiEq : b'.body[fr'.pos]'hlt' = b.body[fr.pos]'hlt)
    (havI : ∀ u ∈ (b.body[fr.pos]'hlt).uses, u ∉ dead)
    (hxmSz : xmms₂.size = 16) (henv : EnvEq dead fr.env fr'.env)
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hpostCall : ∀ g args dsts, b.body[fr.pos]'hlt = .call g args dsts →
      FrameRel q false mem mem ctx { fr with pos := fr.pos + 1, dsts } { fr' with pos := fr'.pos + 1, dsts })
    (hpostInst : ∀ ρ₁ σ₁ mem₁', EnvEq dead ρ₁ σ₁ →
      FrameRel q true mem₁' mem₁' ctx { fr with pos := fr.pos + 1, env := ρ₁ } { fr' with pos := fr'.pos + 1, env := σ₁ })
    (hs : Xv.step q { mem, ctx, xmms := xmms₁, stack := fr :: rest } = .next s₁' c) :
    ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } c.toNat s₂' ∧
      StateRel q s₁' s₂' := by
  by_cases hcall : ∃ g args dsts, b.body[fr.pos]'hlt = .call g args dsts
  · obtain ⟨g, args, dsts, hi⟩ := hcall
    unfold Xv.step at hs; simp only [hfq, hb, hlt, ↓reduceDIte, hi] at hs
    cases hr : readAll fr.env args with
    | none => simp [hr] at hs
    | some vals =>
        have hr' : readAll fr'.env args = some vals :=
          (readAll_congr henv fun u hu => havI u (by simp [hi, Inst.uses, hu])).symm.trans hr
        simp only [hr, bind, Option.bind_some] at hs
        cases he : Xv.enter q g vals with
        | none => simp [he] at hs
        | some callee =>
            simp only [he, Sem.Step.next.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨he', hcal⟩ := enter_rel mem ctx he
            refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := callee :: { fr' with pos := fr'.pos + 1, dsts } :: rest' },
              Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
              ListRel.cons (hpostCall g args dsts hi) hrest⟩
            unfold Xv.step; simp [hfq', hb', hlt', hiEq, hi, hr', he']
  · have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
    have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
      have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
    rw [step_noncall_eq hfq hb hlt hnc] at hs
    cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem ctx (ExternSpec.defaultEnv q.externs) with
    | none => simp [hx] at hs
    | some res =>
        rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
        simp only [hx, Sem.Step.next.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨hex, _⟩ := execXmm_to_exec hnvI hx
        obtain ⟨σ₁, hex', henv'⟩ := inst_exec_congr henv havI hex
        have hx2 := execXmm_of_exec' (xmms := xmms₂) hex'
        refine ⟨{ mem := mem₁', ctx, xmms := xmmAfter (b.body[fr.pos]'hlt) xmms₂,
                  stack := { fr' with pos := fr'.pos + 1, env := σ₁ } :: rest' },
          Sem.Star.single ?_, rfl, xmmAfter_size _ hxmSz,
          (fun hhv => by simp [hfq, hnv] at hhv), hpostInst ρ₁ σ₁ mem₁' henv',
          stackRel_false_mem_irrel hrest⟩
        rw [step_noncall_eq hfq' hb' hlt' (fun g a d h => hnc g a d (hiEq.symm.trans h)), hiEq, optProgram_externs, hx2]

private theorem optProgram_lockstep_next (q : VProgram) :
    ∀ {s₁ s₂ s₁' c}, StateRel q s₁ s₂ → Xv.step q s₁ = .next s₁' c →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ c.toNat s₂' ∧ StateRel q s₁' s₂' := by
  intro s₁ s₂ s₁' c hrel hs
  obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
  obtain ⟨hctx, hxmSz, hxm, hstk⟩ := hrel
  simp only at hctx hxmSz hxm hstk; subst ctx₂
  cases stack₁ with
  | nil => simp [Xv.step] at hs
  | cons fr rest =>
      cases stack₂ with
      | nil => cases hstk
      | cons fr' rest' =>
          obtain ⟨hfr, hrest⟩ := hstk
          obtain ⟨hfn, hd, f, f', hfq, hfq', hcase⟩ := hfr
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
          · -- Unchanged function
            have hmeq := hmeq rfl; subst hmeq
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · by_cases hcall : ∃ g args dsts, blk.body[fr.pos]'hlt = .call g args dsts
                  · obtain ⟨g, args, dsts, hi⟩ := hcall
                    unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte, hi] at hs
                    cases hr : readAll fr.env args with
                    | none => simp [hr] at hs
                    | some vals =>
                        simp only [hr, bind, Option.bind_some] at hs
                        cases he : Xv.enter q g vals with
                        | none => simp [he] at hs
                        | some callee =>
                            simp only [he, Sem.Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨he', hcal⟩ := enter_rel mem₁ ctx₁ he
                            refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                      stack := callee :: { fr with pos := fr.pos + 1, dsts } :: rest' },
                              Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
                              ListRel.cons ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun hc => nomatch hc⟩⟩ hrest⟩
                            unfold Xv.step; simp [hfq', hbl, hlt, hi, hr, he']
                  · have hnc : ∀ g vs rs, blk.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                    rw [step_noncall_eq hfq hbl hlt hnc] at hs
                    by_cases hvec : ∃ vi, blk.body[fr.pos]'hlt = .vec vi
                    · obtain ⟨vi, hi⟩ := hvec
                      have hxmeq : xmms₁ = xmms₂ := hxm (by simp [hfq, funcHasVec_of_vec hbl hlt hi])
                      subst hxmeq
                      rw [hi] at hs; simp only [Inst.execXmm] at hs
                      cases hvx : vi.exec fr.env xmms₁ mem₁ ctx₁ with
                      | none => simp [hvx] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                          simp only [hvx, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          have hsz' : xmms₁'.size = 16 := execXmm_preserves_size (ext := ExternSpec.ExternEnv.empty) hxmSz (i := .vec vi) hvx
                          refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmms₁',
                                    stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                            Sem.Star.single ?_, rfl, hsz', fun _ => rfl,
                            ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => rfl⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
                          rw [step_noncall_eq hfq' hbl hlt hnc, hi]; simp [Inst.execXmm, hvx]
                    · have hnvI : ∀ vi, blk.body[fr.pos]'hlt ≠ .vec vi := fun vi h => hvec ⟨vi, h⟩
                      cases hx : (blk.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                      | none => simp [hx] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                          simp only [hx, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨hex, rfl⟩ := execXmm_to_exec hnvI hx
                          have hx2 := execXmm_of_exec' (xmms := xmms₂) hex
                          refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmmAfter (blk.body[fr.pos]'hlt) xmms₂,
                                    stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                            Sem.Star.single ?_, rfl, xmmAfter_size _ hxmSz, (fun h => by rw [hxm h]),
                            ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => rfl⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
                          rw [step_noncall_eq hfq' hbl hlt hnc, optProgram_externs, hx2]
                · unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte] at hs
                  cases ht : blk.term with
                  | jmp e =>
                      simp only [ht] at hs
                      obtain ⟨s₂', hte', hrel'⟩ :=
                        takeEdge_same (s₁ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                          (s₂ := { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr :: rest' })
                          hfq hfq' rfl rfl rfl hxmSz hxm hrest hs
                      refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                      unfold Xv.step; simp [hfq', hbl, hlt, ht]; exact hte'
                  | jcc p pargs defs cond t e =>
                      simp only [ht] at hs
                      cases hj : execJcc p pargs defs cond fr.env mem₁ ctx₁ with
                      | none => simp [hj] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, mem₁', taken⟩
                          simp only [hj] at hs
                          obtain ⟨s₂', hte', hrel'⟩ :=
                            takeEdge_same (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                              (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₂, stack := fr :: rest' })
                              hfq hfq' rfl rfl rfl hxmSz hxm (stackRel_false_mem_irrel hrest) hs
                          refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                          unfold Xv.step; simp [hfq', hbl, hlt, ht, hj]; exact hte'
                  | ret vs =>
                      simp only [ht] at hs
                      cases hr : readAll fr.env vs with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr] at hs
                          cases rest with
                          | nil => simp at hs
                          | cons cl rs =>
                              cases rest' with
                              | nil => cases hrest
                              | cons cl' rs' =>
                                  cases hrest with
                                  | cons hcl hrs =>
                                      cases hbp : Lir.bindParams cl.env cl.dsts vals with
                                      | none => simp [hbp] at hs
                                      | some ρc =>
                                          simp only [hbp, Sem.Step.next.injEq] at hs
                                          obtain ⟨rfl, rfl⟩ := hs
                                          obtain ⟨σc, hbp', hcl'⟩ := resume_caller_rel (mem := mem₁) hcl hbp
                                          refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                                    stack := { cl' with env := σc, dsts := [] } :: rs' },
                                            Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcl', hrs⟩
                                          unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, hbp']
                  | tail g args =>
                      simp only [ht] at hs
                      cases hr : readAll fr.env args with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr, bind, Option.bind_some] at hs
                          cases he : Xv.enter q g vals with
                          | none => simp [he] at hs
                          | some callee =>
                              simp only [he, Sem.Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨he', hcal⟩ := enter_rel mem₁ ctx₁ he
                              refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' },
                                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal, hrest⟩
                              unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, he']
                  | fail _ => simp [ht] at hs
                  | trap => simp [ht] at hs
          · -- Transformed function (`funcHasVec f = false`)
            rcases hbcase with
              ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, hmeq⟩ |
              ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE, hposCase⟩ |
              ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb, hposCase⟩
            · -- Case 1: unchanged body, remapped terminator
              have hmeq := hmeq rfl; subst hmeq
              have hb'' : f'.blocks[fr'.label]? = some b' := hl'.symm ▸ hb'
              by_cases hlt : fr.pos < b.body.size
              · have hlt' : fr'.pos < b'.body.size := by rw [hpos, hbd]; exact hlt
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt'
                  (by simp [hbd, hpos]) (havB _ (Array.mem_toList_iff.2 (Array.getElem_mem hlt)))
                  hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, (by dsimp only; omega), henv, fun hc => nomatch hc⟩⟩⟩)
                  (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, (by dsimp only; omega), henv', fun _ => rfl⟩⟩⟩) hs
              · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                  (hblks := hblks) hfq hfq' hfn hd hxmSz hb hb'' hlt (by rw [hpos, hbd]; exact hlt)
                  ht havT havE henv (fun t => hl'.symm ▸ hmo t fr.label) hrest hs
            · -- Case 2: unguarded in-place vectorization
              have hb'' : f'.blocks[fr'.label]? = some b' := hl'.symm ▸ hb'
              have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hsz2 : b'.body.size = sp.pfx.length + sp.vec.length + sp.sfx.length := by
                have := congrArg List.length h2; simpa [List.length_append, List.length_map, Nat.add_assoc] using this
              rcases hposCase with ⟨hltP, _, hpos, henv, hmeq⟩ | ⟨_, hgeP, hltS, hpos, ρ₀, henv₀, hexTake⟩ | ⟨hgeE, hpos, henv, hmeq⟩
              · -- 2a: prefix
                have hltP' := hltP rfl; have hmeq := hmeq rfl; subst hmeq
                have hlt : fr.pos < b.body.size := by omega
                have hlt' : fr'.pos < b'.body.size := by omega
                have hi1 : b.body[fr.pos]'hlt = sp.pfx[fr.pos]'hltP' := by
                  have : b.body.toList[fr.pos]'(by simpa using hlt) = sp.pfx[fr.pos]'hltP' := by
                    simp [h1, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                have hi2 : b'.body[fr'.pos]'hlt' = sp.pfx[fr.pos]'hltP' := by
                  have : b'.body.toList[fr'.pos]'(by simpa using hlt') = sp.pfx[fr.pos]'hltP' := by
                    simp [h2, hpos, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt'
                  (hi2.trans hi1.symm) (by rw [hi1]; exact havP _ (List.getElem_mem hltP'))
                  hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE,
                      .inl ⟨(fun hc => nomatch hc), (by dsimp only; omega), (by dsimp only; omega), henv, fun hc => nomatch hc⟩⟩)⟩⟩)
                  (fun ρ₁ σ₁ mem₁' henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE,
                      if hltNext : fr.pos + 1 < sp.pfx.length then
                        .inl ⟨fun _ => hltNext, (by dsimp only; omega), (by dsimp only; omega), henv', fun _ => rfl⟩
                      else
                        .inr (.inl ⟨rfl, (by dsimp only; omega), (by dsimp only; omega), (by dsimp only; omega), ρ₁, henv',
                          (by dsimp only; have h0 : fr.pos + 1 - sp.pfx.length = 0 := (by omega); simp [h0])⟩)⟩)⟩⟩) hs
              · -- 2b: inside slice (stutter until final step, then fire `sp.vec`)
                have hlt : fr.pos < b.body.size := by omega
                have hkLt : fr.pos - sp.pfx.length < sp.slice.length := by omega
                have hiS : b.body[fr.pos]'hlt = sp.slice[fr.pos - sp.pfx.length]'hkLt := by
                  have h1' : b.body.toList[fr.pos]? = some (sp.slice[fr.pos - sp.pfx.length]'hkLt) := by
                    rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                        List.getElem?_eq_getElem hkLt]
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h =>
                  no_call_in_validated_u64_slice hval _ (List.getElem_mem hkLt) g vs rs (hiS.symm.trans h)
                have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
                  have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
                rw [step_noncall_eq hfq hb hlt hnc] at hs
                cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                | none => simp [hx] at hs
                | some res =>
                    rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                    simp only [hx, Sem.Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hex1, _⟩ := execXmm_to_exec hnvI hx
                    rw [hiS] at hex1
                    have hex1' := exec_to_empty (no_extern_in_validated_u64_slice hval _ (List.getElem_mem hkLt)) hex1
                    have hexNext := execSeq_take_succ hkLt hexTake hex1'
                    by_cases hlast : fr.pos + 1 < sp.pfx.length + sp.slice.length
                    · have hsub : fr.pos + 1 - sp.pfx.length = (fr.pos - sp.pfx.length) + 1 := by omega
                      refine ⟨{ mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' },
                        Sem.Star.refl _, rfl, hxmSz, (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE,
                            .inr (.inl ⟨rfl, (by dsimp only; omega), hlast, hpos, ρ₀, henv₀, hsub.symm ▸ hexNext⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
                    · have hfull : sp.slice.take (fr.pos - sp.pfx.length + 1) = sp.slice :=
                        List.take_of_length_le (by omega)
                      rw [hfull] at hexNext
                      obtain ⟨σ₁, hexσ, henv₁⟩ :=
                        execSeq_slow_congr_u64 hval havD havS1 havS2 havS3 henv₀ hexNext
                      have hngFields : sp.guards.needSrc = false ∧ sp.guards.needSrc2 = false ∧ sp.guards.needSrc3 = false := by
                        unfold GuardFlags.any at hng
                        cases h1 : sp.guards.needSrc <;> cases h2 : sp.guards.needSrc2 <;> cases h3 : sp.guards.needSrc3 <;> simp_all
                      obtain ⟨xmms₂', hvecEx, hxmSz', hσDead⟩ :=
                        validateU64Slice_sound hxmSz hval hexσ (fun _ _ =>
                          ⟨(fun h => by rw [hngFields.1] at h; cases h),
                           (fun h => by rw [hngFields.2.1] at h; cases h),
                           (fun h => by rw [hngFields.2.2] at h; cases h)⟩)
                      have henvEnd : EnvEq dead ρ₁ fr'.env := fun u hu =>
                        (henv₁ u hu).trans (hσDead u (fun hsp => hu (hds u hsp)))
                      have hbodyDrop : b'.body.toList = sp.pfx ++ sp.vec.map Inst.vec ++
                          b'.body.toList.drop (sp.pfx.length + sp.vec.length) := by
                        rw [h2]; congr 1
                        rw [List.drop_append_of_le_length (by simp)]
                        have hlenEq : (sp.pfx ++ sp.vec.map Inst.vec).length = sp.pfx.length + sp.vec.length := by simp
                        rw [← hlenEq]; simp
                      have hstar := star_vecSeq (rest := rest') hfq' hb'' sp.pfx.length sp.pfx fr'.env fr'.env xmms₂ xmms₂' mem₂ mem₁'
                        hbodyDrop rfl hvecEx
                      have hfrEq : { fr' with pos := sp.pfx.length, env := fr'.env } = fr' := by
                        cases fr'; simp only at hpos; subst hpos; rfl
                      rw [hfrEq] at hstar
                      refine ⟨_, hstar, rfl, hxmSz', (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE,
                            .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
              · -- 2c: suffix & terminator
                have hmeq := hmeq rfl; subst hmeq
                by_cases hlt : fr.pos < b.body.size
                · have hlt' : fr'.pos < b'.body.size := by omega
                  have hsIdx : fr.pos - (sp.pfx.length + sp.slice.length) < sp.sfx.length := by omega
                  have hi1 : b.body[fr.pos]'hlt = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h1' : b.body.toList[fr.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h1, List.getElem?_append_right (by simp; omega), List.length_append, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                  have hi2 : b'.body[fr'.pos]'hlt' = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h2' : b'.body.toList[fr'.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h2, List.getElem?_append_right (by simp; omega)]
                      have : fr'.pos - (sp.pfx ++ sp.vec.map Inst.vec).length = fr.pos - (sp.pfx.length + sp.slice.length) := by
                        simp; omega
                      rw [this, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt', Option.some.injEq] at h2'; exact h2'
                  exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt'
                    (hi2.trans hi1.symm) (by rw [hi1]; exact havS _ (List.getElem_mem hsIdx))
                    hxmSz henv hrest
                    (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE,
                        .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henv, fun hc => nomatch hc⟩)⟩)⟩⟩)
                    (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hng, hval, hds, havP, havD, havS1, havS2, havS3, havS, havT, havE,
                        .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henv', fun _ => rfl⟩)⟩)⟩⟩) hs
                · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                    (hblks := hblks) hfq hfq' hfn hd hxmSz hb hb'' hlt (by omega)
                    ht havT havE henv (fun t => hl'.symm ▸ hmo t fr.label) hrest hs
            · -- Case 3: guarded 4-block split (`bGuard -> {bFast, bSlow} -> bJoin`)
              have ⟨hr0, hrJ, hG, hF, hS, hJ, hpG, hpF, hpS, hpJ,
                h1, h2G, h2F, h2S, h2J, htG, htF, htS, htJ, hlen, hga, hval, hds,
                ht1, ht2, ht3, ht4, ht5, ht12, ht13, ht14, ht15, ht25, ht35, ht45,
                havP, havD, havS1, havS2, havS3, havS, havT, havE⟩ := hgb
              have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hszG : bG.body.size = sp.pfx.length + (guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).length := by
                have := congrArg List.length h2G; simpa [List.length_append] using this
              have hszF : bF.body.size = sp.vec.length := by
                have := congrArg List.length h2F; simpa [List.length_map] using this
              have hszS : bS.body.size = sp.slice.length := by
                have := congrArg List.length h2S; simpa using this
              have hszJ : bJ.body.size = sp.sfx.length := by
                have := congrArg List.length h2J; simpa using this
              rcases hposCase with ⟨hltP, _, hl', hpos, henv, hmeq⟩ |
                ⟨_, hgeP, hltS, hl', hpos, ρ₀, henv₀, hexTake⟩ |
                ⟨hgeE, hl', hpos, henv, hmeq⟩
              · -- 3a: prefix inside `bGuard`
                have hltP' := hltP rfl; have hmeq := hmeq rfl; subst hmeq
                have hbG' : f'.blocks[fr'.label]? = some bG := hl'.symm ▸ hG
                have hlt : fr.pos < b.body.size := by omega
                have hlt' : fr'.pos < bG.body.size := by omega
                have hi1 : b.body[fr.pos]'hlt = sp.pfx[fr.pos]'hltP' := by
                  have : b.body.toList[fr.pos]'(by simpa using hlt) = sp.pfx[fr.pos]'hltP' := by
                    simp [h1, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                have hi2 : bG.body[fr'.pos]'hlt' = sp.pfx[fr.pos]'hltP' := by
                  have : bG.body.toList[fr'.pos]'(by simpa using hlt') = sp.pfx[fr.pos]'hltP' := by
                    simp [h2G, hpos, List.getElem_append_left hltP']
                  simpa using this
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hbG' hlt hlt'
                  (hi2.trans hi1.symm) (by rw [hi1]; exact havP _ (List.getElem_mem hltP'))
                  hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb,
                      .inl ⟨(fun hc => nomatch hc), (by dsimp only; omega), hl', (by dsimp only; omega), henv, (fun hc => nomatch hc)⟩⟩)⟩⟩)
                  (fun ρ₁ σ₁ mem₁' henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb,
                      if hltNext : fr.pos + 1 < sp.pfx.length then
                        .inl ⟨fun _ => hltNext, (by dsimp only; omega), hl', (by dsimp only; omega), henv', fun _ => rfl⟩
                      else
                        .inr (.inl ⟨rfl, (by dsimp only; omega), (by dsimp only; omega), hl', (by dsimp only; omega), ρ₁, henv',
                          (by dsimp only; have h0 : fr.pos + 1 - sp.pfx.length = 0 := (by omega); simp [h0])⟩)⟩)⟩⟩) hs
              · -- 3b: inside slice (stutter, then fire guard + fast/slow + join in 0 clock ticks!)
                have hlt : fr.pos < b.body.size := by omega
                have hkLt : fr.pos - sp.pfx.length < sp.slice.length := by omega
                have hiS : b.body[fr.pos]'hlt = sp.slice[fr.pos - sp.pfx.length]'hkLt := by
                  have h1' : b.body.toList[fr.pos]? = some (sp.slice[fr.pos - sp.pfx.length]'hkLt) := by
                    rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                        List.getElem?_eq_getElem hkLt]
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h =>
                  no_call_in_validated_u64_slice hval _ (List.getElem_mem hkLt) g vs rs (hiS.symm.trans h)
                have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
                  have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
                rw [step_noncall_eq hfq hb hlt hnc] at hs
                cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                | none => simp [hx] at hs
                | some res =>
                    rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                    simp only [hx, Sem.Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hex1, _⟩ := execXmm_to_exec hnvI hx
                    rw [hiS] at hex1
                    have hex1' := exec_to_empty (no_extern_in_validated_u64_slice hval _ (List.getElem_mem hkLt)) hex1
                    have hexNext := execSeq_take_succ hkLt hexTake hex1'
                    by_cases hlast : fr.pos + 1 < sp.pfx.length + sp.slice.length
                    · have hsub : fr.pos + 1 - sp.pfx.length = (fr.pos - sp.pfx.length) + 1 := by omega
                      refine ⟨{ mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' },
                        Sem.Star.refl _, rfl, hxmSz, (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb,
                            .inr (.inl ⟨rfl, (by dsimp only; omega), hlast, hl', hpos, ρ₀, henv₀, hsub.symm ▸ hexNext⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
                    · -- Final slice step: execute `guardInstsU64`, `guardTermU64`, `bFast`/`bSlow`, `.jmp bJoin`!
                      have hfull : sp.slice.take (fr.pos - sp.pfx.length + 1) = sp.slice :=
                        List.take_of_length_le (by omega)
                      rw [hfull] at hexNext
                      obtain ⟨σ₁, hexσ, _⟩ :=
                        execSeq_slow_congr_u64 hval havD havS1 havS2 havS3 henv₀ hexNext
                      obtain ⟨hokL, hn1Pos, hn2Pos, hn3Pos, ⟨dstP, hdstσ⟩, hsrc1σ, hsrc2σ, hsrc3σ⟩ :=
                        validateU64Slice_prefixes_defined hval hexσ
                      obtain ⟨_, _, _, hs1Ok, hs2Ok, hs3Ok⟩ := LayoutU64.ok_props hokL
                      let evalSrc : AddrPrefix → Word := fun p =>
                        match evalPrefix fr'.env ctx₁ p with | some w => w | none => 0
                      have hchecksNe : guardChecksU64 sp.layout sp.guards ≠ [] := guardChecksU64_nonempty hga
                      have hsrcs : ∀ p d0 span, (p, d0, span) ∈ guardChecksU64 sp.layout sp.guards →
                          evalPrefix fr'.env ctx₁ p = some (evalSrc p) ∧ span < 2 ^ 64 ∧
                          t1 ∉ p.uses ∧ t2 ∉ p.uses ∧ t3 ∉ p.uses ∧ t4 ∉ p.uses ∧ t5 ∉ p.uses := by
                        intro p d0 span hmem
                        unfold guardChecksU64 at hmem
                        simp only [List.mem_append] at hmem
                        rcases hmem with (h1 | h2) | h3
                        · cases hn : sp.guards.needSrc with
                          | false => simp [hn] at h1
                          | true =>
                              simp only [hn, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h1
                              obtain ⟨rfl, rfl, rfl⟩ := h1
                              have hpos := hn1Pos hn
                              obtain ⟨w, hw⟩ := hsrc1σ.resolve_left hpos
                              obtain ⟨_, _, _, hsum⟩ := (LayoutU64.srcRegionOk_props hs1Ok).resolve_left hpos
                              refine ⟨by simp [evalSrc, hw], by unfold LayoutU64.srcSpan; omega,
                                fun h => havS1 hpos _ h ht1, fun h => havS1 hpos _ h ht2,
                                fun h => havS1 hpos _ h ht3, fun h => havS1 hpos _ h ht4,
                                fun h => havS1 hpos _ h ht5⟩
                        · cases hn : sp.guards.needSrc2 with
                          | false => simp [hn] at h2
                          | true =>
                              simp only [hn, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h2
                              obtain ⟨rfl, rfl, rfl⟩ := h2
                              have hpos := hn2Pos hn
                              obtain ⟨w, hw⟩ := hsrc2σ.resolve_left hpos
                              obtain ⟨_, _, _, hsum⟩ := (LayoutU64.srcRegionOk_props hs2Ok).resolve_left hpos
                              refine ⟨by simp [evalSrc, hw], by unfold LayoutU64.src2Span; omega,
                                fun h => havS2 hpos _ h ht1, fun h => havS2 hpos _ h ht2,
                                fun h => havS2 hpos _ h ht3, fun h => havS2 hpos _ h ht4,
                                fun h => havS2 hpos _ h ht5⟩
                        · cases hn : sp.guards.needSrc3 with
                          | false => simp [hn] at h3
                          | true =>
                              simp only [hn, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h3
                              obtain ⟨rfl, rfl, rfl⟩ := h3
                              have hpos := hn3Pos hn
                              obtain ⟨w, hw⟩ := hsrc3σ.resolve_left hpos
                              obtain ⟨_, _, _, hsum⟩ := (LayoutU64.srcRegionOk_props hs3Ok).resolve_left hpos
                              refine ⟨by simp [evalSrc, hw], by unfold LayoutU64.src3Span; omega,
                                fun h => havS3 hpos _ h ht1, fun h => havS3 hpos _ h ht2,
                                fun h => havS3 hpos _ h ht3, fun h => havS3 hpos _ h ht4,
                                fun h => havS3 hpos _ h ht5⟩
                      obtain ⟨ρg, hguardEx, hρgPres, hguardTerm⟩ :=
                        guard_exec_u64 (L := sp.layout) (g := sp.guards) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5)
                          (ρ := fr'.env) (mem := mem₂) (ctx := ctx₁) (dstP := dstP) (evalSrc := evalSrc)
                          hdstσ hsrcs ht12 ht13 ht14 ht15 ht25 ht35 ht45 hchecksNe
                      have hbG' : f'.blocks[fr'.label]? = some bG := hl'.symm ▸ hG
                      have hGdrop : bG.body.toList = sp.pfx ++ guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5 ++
                          bG.body.toList.drop (sp.pfx.length + (guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).length) := by
                        rw [h2G]; simp
                      obtain ⟨xmmsG, hxmSzG, hstarG⟩ :=
                        star_execSeq (rest := rest') hfq' hbG' sp.pfx.length sp.pfx fr'.env ρg xmms₂ mem₂ mem₂
                          hxmSz hGdrop rfl (guardInstsU64_no_call _ _ _ _ _ _ _) hguardEx
                      have hfrEq : { fr' with pos := sp.pfx.length, env := fr'.env } = fr' := by
                        cases fr'; simp only at hpos; subst hpos; rfl
                      rw [hfrEq] at hstarG
                      have henvG : EnvEq dead ρ₀ ρg := fun u hu =>
                        (henv₀ u hu).trans (hρgPres u
                          (fun h => hu (h ▸ ht1)) (fun h => hu (h ▸ ht2)) (fun h => hu (h ▸ ht3))
                          (fun h => hu (h ▸ ht4)) (fun h => hu (h ▸ ht5))).symm
                      obtain ⟨gop, gargs, gdefs, gcond, htermShape⟩ :=
                        guardTermU64_jcc_shape (L := sp.layout) (g := sp.guards) (t3 := t3) (t5 := t5)
                          (fastL := fr.label + 1) (slowL := fr.label + 2) hchecksNe
                      have hjcc := hguardTerm (fr.label + 1) (fr.label + 2)
                      rw [htermShape] at hjcc
                      have hnotLtG : ¬ (sp.pfx.length + (guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).length < bG.body.size) := by
                        omega
                      let dstEnd := dstP + X86.signExtend32 sp.layout.guardDstEndAmode.disp.toUInt32
                      let passed : Bool := (guardChecksU64 sp.layout sp.guards).all fun (p, d0, span) =>
                        decide (span ≤ (dstEnd - (evalSrc p + X86.signExtend32 d0.toUInt32)).toNat)
                      cases hpass : passed with
                      | true =>
                          have hpass' : ((guardChecksU64 sp.layout sp.guards).all fun x =>
                              decide (x.2.2 ≤ (dstP + X86.signExtend32 sp.layout.guardDstEndAmode.disp.toUInt32 -
                                (evalSrc x.1 + X86.signExtend32 x.2.1.toUInt32)).toNat)) = true := hpass
                          have hstepJcc : Xv.step (optProgram q)
                              { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                                stack := { fr' with pos := sp.pfx.length + (guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).length, env := ρg } :: rest' } =
                              .next { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                                      stack := { fr' with label := fr.label + 1, pos := 0, env := ρg } :: rest' } false := by
                            unfold Xv.step
                            simp only [hfq', hl', hG, hnotLtG, ↓reduceDIte, htG, htermShape, hjcc, hpass',
                              ↓reduceIte, Xv.takeEdge, readAll, List.mapM_nil, pure, hF, hpF, Lir.bindParams]
                            have hclkF : decide (fr.label + 1 ≤ fr.label) = false := by simp
                            rw [hclkF]
                          obtain ⟨σ1g, hexσg, henv₁g⟩ :=
                            execSeq_slow_congr_u64 hval havD havS1 havS2 havS3 henvG hexNext
                          have hdstρg : evalPrefix ρg ctx₁ sp.layout.dst = some dstP :=
                            (evalPrefix_congr fun u hu => hρgPres u
                              (fun h => havD u hu (h ▸ ht1)) (fun h => havD u hu (h ▸ ht2))
                              (fun h => havD u hu (h ▸ ht3)) (fun h => havD u hu (h ▸ ht4))
                              (fun h => havD u hu (h ▸ ht5))).trans hdstσ
                          have hdisjAll : ∀ dP, evalPrefix ρg ctx₁ sp.layout.dst = some dP →
                              (sp.guards.needSrc = true → ∀ sP, evalPrefix ρg ctx₁ sp.layout.src = some sP →
                                DstRegionDisjointU64 sp.layout dP sP sp.layout.srcDisp0 sp.layout.srcCount) ∧
                              (sp.guards.needSrc2 = true → ∀ sP, evalPrefix ρg ctx₁ sp.layout.src2 = some sP →
                                DstRegionDisjointU64 sp.layout dP sP sp.layout.src2Disp0 sp.layout.src2Count) ∧
                              (sp.guards.needSrc3 = true → ∀ sP, evalPrefix ρg ctx₁ sp.layout.src3 = some sP →
                                DstRegionDisjointU64 sp.layout dP sP sp.layout.src3Disp0 sp.layout.src3Count) := by
                            intro dP hdP
                            rw [hdstρg] at hdP; injection hdP with hdP; subst hdP
                            have hallChecks := List.all_eq_true.1 hpass
                            refine ⟨?_, ?_, ?_⟩
                            · intro hn sP hsP
                              have hpos := hn1Pos hn
                              have hmem : (sp.layout.src, sp.layout.srcDisp0, sp.layout.dstSpan + sp.layout.srcSpan - 1) ∈
                                  guardChecksU64 sp.layout sp.guards := by
                                unfold guardChecksU64; simp [hn]
                              have hck := hallChecks _ hmem
                              have hsrcEq : evalPrefix fr'.env ctx₁ sp.layout.src = some sP :=
                                (evalPrefix_congr fun u hu => (hρgPres u
                                  (fun h => havS1 hpos u hu (h ▸ ht1)) (fun h => havS1 hpos u hu (h ▸ ht2))
                                  (fun h => havS1 hpos u hu (h ▸ ht3)) (fun h => havS1 hpos u hu (h ▸ ht4))
                                  (fun h => havS1 hpos u hu (h ▸ ht5))).symm).trans hsP
                              have hevS : evalSrc sp.layout.src = sP := by simp [evalSrc, hsrcEq]
                              simp only [hevS, decide_eq_true_eq] at hck
                              exact dstRegionDisjointU64_of_guard hokL hs1Ok hpos (by simpa [LayoutU64.srcSpan, dstEnd] using hck)
                            · intro hn sP hsP
                              have hpos := hn2Pos hn
                              have hmem : (sp.layout.src2, sp.layout.src2Disp0, sp.layout.dstSpan + sp.layout.src2Span - 1) ∈
                                  guardChecksU64 sp.layout sp.guards := by
                                unfold guardChecksU64; simp [hn]
                              have hck := hallChecks _ hmem
                              have hsrcEq : evalPrefix fr'.env ctx₁ sp.layout.src2 = some sP :=
                                (evalPrefix_congr fun u hu => (hρgPres u
                                  (fun h => havS2 hpos u hu (h ▸ ht1)) (fun h => havS2 hpos u hu (h ▸ ht2))
                                  (fun h => havS2 hpos u hu (h ▸ ht3)) (fun h => havS2 hpos u hu (h ▸ ht4))
                                  (fun h => havS2 hpos u hu (h ▸ ht5))).symm).trans hsP
                              have hevS : evalSrc sp.layout.src2 = sP := by simp [evalSrc, hsrcEq]
                              simp only [hevS, decide_eq_true_eq] at hck
                              exact dstRegionDisjointU64_of_guard hokL hs2Ok hpos (by simpa [LayoutU64.src2Span, dstEnd] using hck)
                            · intro hn sP hsP
                              have hpos := hn3Pos hn
                              have hmem : (sp.layout.src3, sp.layout.src3Disp0, sp.layout.dstSpan + sp.layout.src3Span - 1) ∈
                                  guardChecksU64 sp.layout sp.guards := by
                                unfold guardChecksU64; simp [hn]
                              have hck := hallChecks _ hmem
                              have hsrcEq : evalPrefix fr'.env ctx₁ sp.layout.src3 = some sP :=
                                (evalPrefix_congr fun u hu => (hρgPres u
                                  (fun h => havS3 hpos u hu (h ▸ ht1)) (fun h => havS3 hpos u hu (h ▸ ht2))
                                  (fun h => havS3 hpos u hu (h ▸ ht3)) (fun h => havS3 hpos u hu (h ▸ ht4))
                                  (fun h => havS3 hpos u hu (h ▸ ht5))).symm).trans hsP
                              have hevS : evalSrc sp.layout.src3 = sP := by simp [evalSrc, hsrcEq]
                              simp only [hevS, decide_eq_true_eq] at hck
                              exact dstRegionDisjointU64_of_guard hokL hs3Ok hpos (by simpa [LayoutU64.src3Span, dstEnd] using hck)
                          obtain ⟨xmmsF, hvecEx, hxmSzF, hσDead⟩ :=
                            validateU64Slice_sound hxmSzG hval hexσg hdisjAll
                          have henvEnd : EnvEq dead ρ₁ ρg := fun u hu =>
                            (henv₁g u hu).trans (hσDead u (fun hsp => hu (hds u hsp)))
                          have hFdrop : bF.body.toList = [] ++ sp.vec.map Inst.vec ++
                              bF.body.toList.drop (([] : List (Inst VReg)).length + sp.vec.length) := by
                            rw [h2F]; simp
                          have hstarF := star_vecSeq (fr := { fr' with label := fr.label + 1, pos := 0, env := ρg }) (rest := rest')
                            hfq' hF 0 [] ρg ρg xmmsG xmmsF mem₂ mem₁' hFdrop rfl hvecEx
                          have hnotLtF : ¬ (0 + sp.vec.length < bF.body.size) := by omega
                          have hstepJmpF : Xv.step (optProgram q)
                              { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                                stack := { fr' with label := fr.label + 1, pos := 0 + sp.vec.length, env := ρg } :: rest' } =
                              .next { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                                      stack := { fr' with label := fr.label + 3, pos := 0, env := ρg } :: rest' } false := by
                            unfold Xv.step
                            simp only [hfq', hF, hnotLtF, ↓reduceDIte, htF, Xv.takeEdge, readAll,
                              List.mapM_nil, pure, hJ, hpJ, Lir.bindParams]
                            have hclkJ : decide (fr.label + 3 ≤ fr.label + 1) = false := by simp
                            rw [hclkJ]
                          have hstarAll : Sem.Star (Xv.step (optProgram q))
                              { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0
                              { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                                stack := { fr' with label := fr.label + 3, pos := 0, env := ρg } :: rest' } :=
                            hstarG.trans (Sem.Star.free hstepJcc (hstarF.trans (Sem.Star.single hstepJmpF)))
                          refine ⟨_, hstarAll, rfl, hxmSzF, (fun hhv => by simp [hfq, hnv] at hhv),
                            ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                              .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb,
                                .inr (.inr ⟨(by dsimp only; omega), rfl, (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
                      | false =>
                          have hpass' : ((guardChecksU64 sp.layout sp.guards).all fun x =>
                              decide (x.2.2 ≤ (dstP + X86.signExtend32 sp.layout.guardDstEndAmode.disp.toUInt32 -
                                (evalSrc x.1 + X86.signExtend32 x.2.1.toUInt32)).toNat)) = false := hpass
                          have hstepJcc : Xv.step (optProgram q)
                              { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                                stack := { fr' with pos := sp.pfx.length + (guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).length, env := ρg } :: rest' } =
                              .next { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                                      stack := { fr' with label := fr.label + 2, pos := 0, env := ρg } :: rest' } false := by
                            unfold Xv.step
                            simp only [hfq', hl', hG, hnotLtG, ↓reduceDIte, htG, htermShape, hjcc, hpass',
                              Bool.false_eq_true, ↓reduceIte, Xv.takeEdge, readAll, List.mapM_nil,
                              pure, hS, hpS, Lir.bindParams]
                            have hclkS : decide (fr.label + 2 ≤ fr.label) = false := by simp
                            rw [hclkS]
                          obtain ⟨σEnd, hslowEx, henvEnd⟩ :=
                            execSeq_slow_congr_u64 hval havD havS1 havS2 havS3 henvG hexNext
                          have hSdrop : bS.body.toList = [] ++ sp.slice ++
                              bS.body.toList.drop (([] : List (Inst VReg)).length + sp.slice.length) := by
                            rw [h2S]; simp
                          obtain ⟨xmmsS, hxmSzS, hstarS⟩ :=
                            star_execSeq (fr := { fr' with label := fr.label + 2, pos := 0, env := ρg }) (rest := rest')
                              hfq' hS 0 [] ρg σEnd xmmsG mem₂ mem₁' hxmSzG hSdrop rfl
                              (no_call_in_validated_u64_slice hval) hslowEx
                          have hnotLtS : ¬ (0 + sp.slice.length < bS.body.size) := by omega
                          have hstepJmpS : Xv.step (optProgram q)
                              { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                                stack := { fr' with label := fr.label + 2, pos := 0 + sp.slice.length, env := σEnd } :: rest' } =
                              .next { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                                      stack := { fr' with label := fr.label + 3, pos := 0, env := σEnd } :: rest' } false := by
                            unfold Xv.step
                            simp only [hfq', hS, hnotLtS, ↓reduceDIte, htS, Xv.takeEdge, readAll,
                              List.mapM_nil, pure, hJ, hpJ, Lir.bindParams]
                            have hclkJ : decide (fr.label + 3 ≤ fr.label + 2) = false := by simp
                            rw [hclkJ]
                          have hstarAll : Sem.Star (Xv.step (optProgram q))
                              { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0
                              { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                                stack := { fr' with label := fr.label + 3, pos := 0, env := σEnd } :: rest' } :=
                            hstarG.trans (Sem.Star.free hstepJcc (hstarS.trans (Sem.Star.single hstepJmpS)))
                          refine ⟨_, hstarAll, rfl, hxmSzS, (fun hhv => by simp [hfq, hnv] at hhv),
                            ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                              .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb,
                                .inr (.inr ⟨(by dsimp only; omega), rfl, (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
              · -- 3c: suffix & terminator inside `bJoin` (`l + 3`)
                have hmeq := hmeq rfl; subst hmeq
                have hbJ' : f'.blocks[fr'.label]? = some bJ := hl'.symm ▸ hJ
                by_cases hlt : fr.pos < b.body.size
                · have hlt' : fr'.pos < bJ.body.size := by omega
                  have hsIdx : fr.pos - (sp.pfx.length + sp.slice.length) < sp.sfx.length := by omega
                  have hi1 : b.body[fr.pos]'hlt = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h1' : b.body.toList[fr.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h1, List.getElem?_append_right (by simp; omega), List.length_append, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                  have hi2 : bJ.body[fr'.pos]'hlt' = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have : bJ.body.toList[fr'.pos]'(by simpa using hlt') = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                      simp [h2J, hpos]
                    simpa using this
                  exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hbJ' hlt hlt'
                    (hi2.trans hi1.symm) (by rw [hi1]; exact havS _ (List.getElem_mem hsIdx))
                    hxmSz henv hrest
                    (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb,
                        .inr (.inr ⟨(by dsimp only; omega), hl', (by dsimp only; omega), henv, fun hc => nomatch hc⟩)⟩)⟩⟩)
                    (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inr ⟨sp, t1, t2, t3, t4, t5, bG, bF, bS, bJ, hgb,
                        .inr (.inr ⟨(by dsimp only; omega), hl', (by dsimp only; omega), henv', fun _ => rfl⟩)⟩)⟩⟩) hs
                · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                    (hblks := hblks) hfq hfq' hfn hd hxmSz hb hbJ' hlt (by omega)
                    htJ havT havE henv (fun t => hl'.symm ▸ hrJ t) hrest hs

private theorem optProgram_lockstep_final (q : VProgram) :
    ∀ {s₁ s₂ r}, StateRel q s₁ s₂ → Sem.Final (Xv.step q s₁) r → r ≠ .stuck →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ 0 s₂' ∧ Sem.Final (Xv.step (optProgram q) s₂') r := by
  intro s₁ s₂ r hrel hf hr
  generalize hs : Xv.step q s₁ = st at hf
  obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
  obtain ⟨hctx, hxmSz, hxm, hstk⟩ := hrel
  simp only at hctx hxmSz hxm hstk; subst ctx₂
  have hnotStuck : st ≠ .stuck := by cases hf with | stuck => exact absurd rfl hr | done => simp | fail => simp | trap => simp
  cases stack₁ with
  | nil => simp [Xv.step] at hs; exact absurd hs.symm hnotStuck
  | cons fr rest =>
      cases stack₂ with
      | nil => cases hstk
      | cons fr' rest' =>
          obtain ⟨hfr, hrest⟩ := hstk
          obtain ⟨hfn, hd, f, f', hfq, hfq', hcase⟩ := hfr
          have hblockDone : ∀ (b b' : Block VReg) (remap : Label → Label)
              (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
              (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
              (hterm : b'.term = mapTerm remap b.term)
              (hretEq : ∀ vs vals, b.term = .ret vs → readAll fr.env vs = some vals → readAll fr'.env vs = some vals)
              (hmeq : mem₁ = mem₂),
              ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0 s₂' ∧
                Sem.Final (Xv.step (optProgram q) s₂') r := by
            intro b b' remap hb hb' hnotLt hnotLt' hterm hretEq hmeq
            subst hmeq
            have hft := step_notLt_final_term (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hnotLt
            cases hf with
            | stuck => exact absurd rfl hr
            | done =>
                rename_i v
                obtain ⟨vs, vals, ht, hr0, hrestNil, rfl⟩ := hft.1 v hs
                subst hrestNil; cases hrest
                have hr' := hretEq vs vals ht hr0
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := [fr'] } = .done (vals, mem₁) := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr']
                exact ⟨_, .refl _, hst2 ▸ .done⟩
            | fail =>
                rename_i code
                have ht := hft.2.1 code hs
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .fail code := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm]
                exact ⟨_, .refl _, hst2 ▸ .fail⟩
            | trap =>
                have ht := hft.2.2 hs
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .trap := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm]
                exact ⟨_, .refl _, hst2 ▸ .trap⟩
          have hltImpossible : ∀ (b : Block VReg), f.blocks[fr.label]? = some b → fr.pos < b.body.size → False := by
            intro b hb hlt
            have hne := step_lt_ne_final (rest := rest) (ctx := ctx₁) (xmms := xmms₁) (mem := mem₁) hfq hb hlt
            cases hf with
            | stuck => exact absurd rfl hr
            | done => exact hne.1 _ hs
            | fail => exact hne.2.1 _ hs
            | trap => exact hne.2.2 hs
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
          · have hmeq := hmeq rfl
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs; exact absurd hs.symm hnotStuck
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · exact False.elim (hltImpossible blk hbl hlt)
                · exact hblockDone blk blk id hbl hbl hlt hlt (mapTerm_id _).symm (fun _ _ _ h => h) hmeq
          · rcases hbcase with
              ⟨b', hb', hl', _, hbd, ht, _, havT, _, hpos, henv, hmeq⟩ |
              ⟨b', sp, hb', hl', _, ht, h1, h2, _, _, _, _, _, _, _, _, _, _, havT, _, hposCase⟩ |
              ⟨sp, _, _, _, _, _, _, _, _, bJ, hgb, hposCase⟩
            · by_cases hlt : fr.pos < b.body.size
              · exact False.elim (hltImpossible b hb hlt)
              · exact hblockDone b b' remap hb (hl'.symm ▸ hb') hlt (by rw [hpos, hbd]; exact hlt) ht
                  (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                  (hmeq rfl)
            · have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hsz2 : b'.body.size = sp.pfx.length + sp.vec.length + sp.sfx.length := by
                have := congrArg List.length h2; simpa [List.length_append, List.length_map, Nat.add_assoc] using this
              rcases hposCase with ⟨hltP, _, _, _, _⟩ | ⟨_, _, hltS, _, _, _, _⟩ | ⟨hgeE, hpos, henv, hmeq⟩
              · exact False.elim (hltImpossible b hb (by have := hltP rfl; omega))
              · exact False.elim (hltImpossible b hb (by omega))
              · by_cases hlt : fr.pos < b.body.size
                · exact False.elim (hltImpossible b hb hlt)
                · exact hblockDone b b' remap hb (hl'.symm ▸ hb') hlt (by omega) ht
                    (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                    (hmeq rfl)
            · have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length hgb.h1; simpa [List.length_append, Nat.add_assoc] using this
              have hszJ : bJ.body.size = sp.sfx.length := by
                have := congrArg List.length hgb.h2J; simpa using this
              rcases hposCase with ⟨hltP, _, _, _, _, _⟩ | ⟨_, _, hltS, _, _, _, _, _⟩ | ⟨hgeE, hl', hpos, henv, hmeq⟩
              · exact False.elim (hltImpossible b hb (by have := hltP rfl; omega))
              · exact False.elim (hltImpossible b hb (by omega))
              · by_cases hlt : fr.pos < b.body.size
                · exact False.elim (hltImpossible b hb hlt)
                · exact hblockDone b bJ remap hb (hl'.symm ▸ hgb.hJ) hlt (by omega) hgb.htJ
                    (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => hgb.havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                    (hmeq rfl)

private theorem optProgram_lockstep (q : VProgram) :
    Xv.Validate.LockStep (Xv.step q) (Xv.step (optProgram q)) (StateRel q) where
  next := optProgram_lockstep_next q
  final := optProgram_lockstep_final q

/-! ## 6. Public capstone theorems -/

theorem optFunc_spec (f : Func VReg) :
    (optFunc f).params = f.params ∧
    (optFunc f).results = f.results ∧
    (optFunc f).conv = f.conv := by
  cases funcOptU64_of_optFunc f with
  | same h => rw [h]; exact ⟨rfl, rfl, rfl⟩
  | opt h1 h2 h3 _ _ _ _ _ _ _ => exact ⟨h1, h2, h3⟩

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel mem ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx = some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, X86.Xmms.size_empty, fun _ => rfl, hrel, .nil⟩
      exact (optProgram_lockstep q).eq hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi') hk

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) := by
  cases hi : Xv.State.initial q args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval q k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩,
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel mem ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx = some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, X86.Xmms.size_empty, fun _ => rfl, hrel, .nil⟩
      exact (optProgram_lockstep q).sim hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi')

end IxCC.Xv.Select.Proof.RegSimdU64
