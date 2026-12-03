import IxCC.Rt.Rc.Array.Proof.UnifiedRelease
import IxCC.Rt.Rc.Array.Proof.OpsRefuse
import IxCC.Rt.Rc.Array.Proof.OpsCopySliceBoxed
import IxCC.Rt.Rc.Array.Wrappers
import IxCC.Own.Plain.Semantics
import IxCC.Own.Plain.Proof.Bounds
import IxCC.Own.Rc.Proof.Allocation
import IxCC.Own.Rc.Reuse
import IxCC.Own.Rc.Proof.Shape
import IxCC.Rt.Rc.Gen.Proof.AllocFree
import IxCC.Rt.Rc.Gen.Proof.AllocBump
import IxCC.Rt.Rc.Gen.Proof.AllocFailure
import IxCC.Rt.Rc.Gen.Proof.Scanned
import IxCC.Rt.Rc.Gen.Proof.LiveMemory

/-! # Fundamental Unified-Heap Operations (`IxCC.Rt.Rc.Array.Proof.UnifiedBasic`)

Establishes the core `UnifiedAllocatorReady` transition theorems shared by all certified RC array
wrappers and the whole-program physical simulation:

* Tagged word / immediate / address-map helpers (`valueWord_nonloc_odd`, `valueWord_nat_shr1`,
  `retag_size_eval`, `placeAddr_old`, `placeAddr_new`).
* `CountWords` disjointness from `AllocBytes` and non-mentioned live slots (`countWords_apart`).
* `Procs.inc` over `UnifiedAllocatorReady` (`UnifiedAllocatorReady.inc_or_fails`), returning either
  an updated `UnifiedAllocatorReady` + `IncStep` + `Returns0` or `.resource .heap` on saturation.
* `Ops.incs` over `UnifiedAllocatorReady` (`UnifiedAllocatorReady.incList_or_fails`), returning
  either `incList` + `IncAll` + `UnifiedAllocatorReady` or a `.resource .heap` trace from `Ops.incs`.
* Unified slot installation after `AllocStep` (`UnifiedAllocatorReady.install_fresh_cell`,
  `install_fresh_arr`, `install_fresh_arr_dec`), in-place unique array replacement
  (`replace_unique_arr`), and unique growing array update (`grow_unique_arr`). -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell dropAll releaseOne CanDup HeapOk BodyOk
  edgeCount reuseCell)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64)
open IxCC.Rt (maxFields maxTag)
open IxCC.Rt.Rc (maxClass maxCount classWords classBytes classWords_pos classWords_le_max)
open IxCC.Rt.Rc.Gen (arrayScan ProtectedFrame)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind FreeChain freeHeadAddress
  bumpAddress limitAddress storeCount countAddress storeCount_frame cell_offset4)
open IxCC.X86 (Memory Width)
open Ops

/-! ## Section 1: Tagged words, address maps, and slot helpers -/

/-- Update an address map at a fresh location `fresh ↦ address` (definitionally equal to
`Cfg.Rc.Native.placeFresh`). -/
def placeAddr (addresses : AddressMap) (fresh : Nat) (address : Word) : AddressMap :=
  fun l => if l = fresh then some address else addresses l

theorem placeAddr_new (addresses : AddressMap) (fresh : Nat) (address : Word) :
    valueWord (placeAddr addresses fresh address) (.loc fresh) = some address := by
  simp [valueWord, placeAddr]

theorem placeAddr_old {addresses : AddressMap} {fresh : Nat} {address : Word}
    {v : RVal} (hb : Own.Plain.Bounded fresh v) :
    valueWord (placeAddr addresses fresh address) v = valueWord addresses v := by
  cases v with
  | loc l =>
    have hlt : l < fresh := hb
    simp [valueWord, placeAddr, Nat.ne_of_lt hlt]
  | lit lit => cases lit <;> rfl
  | ctor0 _ => rfl
  | erased => rfl

theorem listRel_valueWord_placeAddr {addresses : AddressMap} {fresh : Nat} {address : Word}
    {vs : List RVal} {ws : List Word}
    (hrel : ListRel (fun v w => valueWord addresses v = some w) vs ws)
    (hb : ∀ v ∈ vs, Own.Plain.Bounded fresh v) :
    ListRel (fun v w => valueWord (placeAddr addresses fresh address) v = some w) vs ws := by
  induction hrel with
  | nil => exact .nil
  | cons hv _ ih =>
    exact .cons (by rw [placeAddr_old (hb _ List.mem_cons_self)]; exact hv)
      (ih (fun v hm => hb v (List.mem_cons_of_mem _ hm)))

theorem listRel_arrElemRel_placeAddr {addresses : AddressMap} {fresh : Nat} {address : Word}
    {k : ElemKind} {vs : List RVal} {ws : List Word}
    (hrel : ListRel (arrElemRel addresses k) vs ws)
    (hb : ∀ v ∈ vs, Own.Plain.Bounded fresh v) :
    ListRel (arrElemRel (placeAddr addresses fresh address) k) vs ws := by
  induction hrel with
  | nil => exact .nil
  | cons hv _ ih =>
    exact .cons (arrElemRel_congr hv (placeAddr_old (hb _ List.mem_cons_self)))
      (ih (fun v hm => hb v (List.mem_cons_of_mem _ hm)))

theorem SupportedKind.eq_of_tag {k1 k2 : ElemKind} (h1 : SupportedKind k1) (h2 : SupportedKind k2)
    (htag : k1.tag = k2.tag) : k1 = k2 := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    simp_all [ElemKind.tag, X86.ELFRodata.tagBoxedArray, X86.ELFRodata.tagByteArray, tagU32Array]

private theorem exists_testBit_of_ne_zero {n : Nat} (hne : n ≠ 0) :
    ∃ j, n.testBit j = true := by
  by_cases hex : ∃ j, n.testBit j = true
  · exact hex
  · exfalso
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    have hfj : ¬ n.testBit j = true := fun ht => hex ⟨j, ht⟩
    simp [Bool.eq_false_iff.mpr hfj]

theorem maskNotU8_eq_one_iff (w : Word) :
    (w &&& maskNotU8) = 1 ↔ w.toNat % 2 = 1 ∧ w.toNat < 512 := by
  constructor
  · intro h
    have hmod : w.toNat % 2 = 1 := by
      have := congrArg (fun x : Word => x.toNat.testBit 0) h
      simp [UInt64.toNat_and, maskNotU8] at this
      exact this
    have hlt : w.toNat < 512 := by
      by_cases hlt' : w.toNat < 512
      · exact hlt'
      · exfalso
        have hdiv : 0 < w.toNat / 512 := by omega
        have hne0 : w.toNat >>> 9 ≠ 0 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.ne_of_gt hdiv
        obtain ⟨j, hj⟩ := exists_testBit_of_ne_zero hne0
        rw [Nat.testBit_shiftRight] at hj
        have hjLt : 9 + j < 64 := by
          by_cases h64 : 9 + j < 64
          · exact h64
          · exfalso
            have hlt64 : w.toNat < 2 ^ (9 + j) :=
              Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (n := 2) (by omega) (by omega))
            rw [Nat.testBit_lt_two_pow hlt64] at hj; cases hj
        have hmask : maskNotU8.toNat.testBit (9 + j) = true := by
          have hm : ∀ i < 64, 9 ≤ i → maskNotU8.toNat.testBit i = true := by decide
          exact hm (9 + j) hjLt (by omega)
        have h1 := congrArg (fun x : Word => x.toNat.testBit (9 + j)) h
        rw [UInt64.toNat_and, Nat.testBit_and, hj, hmask] at h1
        have h1f : (1 : Word).toNat.testBit (9 + j) = false := by
          rw [show (1 : Word).toNat = 1 from rfl, Nat.testBit_lt_two_pow]
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 9 + j by omega)
          omega
        rw [h1f] at h1; cases h1
    exact ⟨hmod, hlt⟩
  · rintro ⟨hmod, hlt⟩
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt64.toNat_and, Nat.testBit_and]
    cases i with
    | zero =>
      have hw0 : w.toNat.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hmod]
      simp [hw0, maskNotU8]
    | succ k =>
      have h1f : (1 : Word).toNat.testBit (k + 1) = false := by
        rw [show (1 : Word).toNat = 1 from rfl, Nat.testBit_lt_two_pow]
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ k + 1 by omega)
        omega
      rw [h1f]
      by_cases hk : k + 1 < 9
      · have hm : ∀ j < 9, 1 ≤ j → maskNotU8.toNat.testBit j = false := by decide
        rw [hm (k + 1) hk (by omega)]; simp
      · have hpow : 512 ≤ 2 ^ (k + 1) := by
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show 9 ≤ k + 1 by omega)
          simpa using this
        have hw : w.toNat < 2 ^ (k + 1) := Nat.lt_of_lt_of_le hlt hpow
        rw [Nat.testBit_lt_two_pow hw]; simp

theorem maskNotU32_eq_one_iff (w : Word) :
    (w &&& maskNotU32) = 1 ↔ w.toNat % 2 = 1 ∧ w.toNat < 2 ^ 33 := by
  constructor
  · intro h
    have hmod : w.toNat % 2 = 1 := by
      have := congrArg (fun x : Word => x.toNat.testBit 0) h
      simp [UInt64.toNat_and, maskNotU32] at this
      exact this
    have hlt : w.toNat < 2 ^ 33 := by
      by_cases hlt' : w.toNat < 2 ^ 33
      · exact hlt'
      · exfalso
        have hdiv : 0 < w.toNat / 2 ^ 33 := by omega
        have hne0 : w.toNat >>> 33 ≠ 0 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.ne_of_gt hdiv
        obtain ⟨j, hj⟩ := exists_testBit_of_ne_zero hne0
        rw [Nat.testBit_shiftRight] at hj
        have hjLt : 33 + j < 64 := by
          by_cases h64 : 33 + j < 64
          · exact h64
          · exfalso
            have hlt64 : w.toNat < 2 ^ (33 + j) :=
              Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (n := 2) (by omega) (by omega))
            rw [Nat.testBit_lt_two_pow hlt64] at hj; cases hj
        have hmask : maskNotU32.toNat.testBit (33 + j) = true := by
          have hm : ∀ i < 64, 33 ≤ i → maskNotU32.toNat.testBit i = true := by decide
          exact hm (33 + j) hjLt (by omega)
        have h1 := congrArg (fun x : Word => x.toNat.testBit (33 + j)) h
        rw [UInt64.toNat_and, Nat.testBit_and, hj, hmask] at h1
        have h1f : (1 : Word).toNat.testBit (33 + j) = false := by
          rw [show (1 : Word).toNat = 1 from rfl, Nat.testBit_lt_two_pow]
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 33 + j by omega)
          omega
        rw [h1f] at h1; cases h1
    exact ⟨hmod, hlt⟩
  · rintro ⟨hmod, hlt⟩
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt64.toNat_and, Nat.testBit_and]
    cases i with
    | zero =>
      have hw0 : w.toNat.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hmod]
      simp [hw0, maskNotU32]
    | succ k =>
      have h1f : (1 : Word).toNat.testBit (k + 1) = false := by
        rw [show (1 : Word).toNat = 1 from rfl, Nat.testBit_lt_two_pow]
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ k + 1 by omega)
        omega
      rw [h1f]
      by_cases hk : k + 1 < 33
      · have hm : ∀ j < 33, 1 ≤ j → maskNotU32.toNat.testBit j = false := by decide
        rw [hm (k + 1) hk (by omega)]; simp
      · have hpow : 2 ^ 33 ≤ 2 ^ (k + 1) :=
          Nat.pow_le_pow_right (n := 2) (by omega) (show 33 ≤ k + 1 by omega)
        have hw : w.toNat < 2 ^ (k + 1) := Nat.lt_of_lt_of_le hlt hpow
        rw [Nat.testBit_lt_two_pow hw]; simp

theorem packed_shr1_retag {w : Word} (hmod : w.toNat % 2 = 1) :
    BinOp.eval .shr .w64 w 1 = some (w >>> 1) ∧
    (w >>> 1).toNat = w.toNat / 2 ∧
    (((w >>> 1) <<< 1) ||| 1) = w := by
  have hshr_nat : (w >>> 1).toNat = w.toNat / 2 := by
    rw [UInt64.toNat_shiftRight, show (1 : Word).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]
  refine ⟨by simp [BinOp.eval, shiftMask, show ((1 : Word) &&& 63) = 1 from rfl], hshr_nat, ?_⟩
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (1 : Word).toNat % 64 = 1 from rfl,
    Nat.testBit_or, Nat.shiftLeft_eq]
  have hlt2 : (w >>> 1).toNat * 2 ^ 1 < 2 ^ 64 := by
    have := w.toNat_lt; omega
  rw [Nat.mod_eq_of_lt hlt2, show (w >>> 1).toNat * 2 ^ 1 = 2 * (w.toNat / 2) by omega,
    Rt.Proof.testBit_two_mul]
  cases i with
  | zero =>
    rw [show (1 : Word).toNat = 1 from rfl, Nat.testBit_zero, Nat.testBit_zero]
    simp [hmod]
  | succ k =>
    have h1f : (1 : Word).toNat.testBit (k + 1) = false := by
      rw [show (1 : Word).toNat = 1 from rfl, Nat.testBit_lt_two_pow]
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ k + 1 by omega)
      omega
    rw [h1f, Bool.or_false, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    simp

theorem arrElemRel_u32_of_u8 {addresses : AddressMap} {v : RVal} {x : Word}
    (h : arrElemRel addresses (.packed .w8) v x) :
    arrElemRel addresses (.packed .w32) v x := by
  rcases h with ⟨hnl, hfits, hvw⟩
  refine ⟨hnl, ?_, hvw⟩
  simp only [ElemKind.Fits, ElemKind.width, X86.Width.bits] at hfits ⊢
  omega

theorem arrElemRel_boxed_of_packed {addresses : AddressMap} {pw : X86.Width} {v : RVal} {x : Word}
    (h : arrElemRel addresses (.packed pw) v x) :
    arrElemRel addresses .boxed v ((x <<< 1) ||| 1) :=
  h.2.2

theorem arrElemRel_packed_retag {addresses : AddressMap} {pw : X86.Width} {v : RVal} {x : Word}
    (h : arrElemRel addresses (.packed pw) v x) :
    BinOp.eval .shl .w64 x 1 = some (x <<< 1) ∧
    BinOp.eval .or .w64 (x <<< 1) 1 = some ((x <<< 1) ||| 1) ∧
    valueWord addresses v = some ((x <<< 1) ||| 1) :=
  ⟨by simp [BinOp.eval, shiftMask, show ((1 : Word) &&& 63) = 1 from rfl],
   by simp [BinOp.eval],
   h.2.2⟩

theorem arrElemRel_packed_fits_lt {addresses : AddressMap} {pw : X86.Width} {v : RVal} {x : Word}
    (h : arrElemRel addresses (.packed pw) v x) :
    x.toNat < 2 ^ pw.bits :=
  h.2.1

theorem arrElemRel_packed_add_retag {addresses : AddressMap} {pw : X86.Width} {v : RVal} {x : Word}
    (hpw : pw = .w8 ∨ pw = .w32) (h : arrElemRel addresses (.packed pw) v x) :
    (x <<< 1) + (1 : Word) = (x <<< 1) ||| (1 : Word) := by
  have hlt : x.toNat < 2 ^ 32 := by
    have hf := h.2.1
    rcases hpw with rfl | rfl <;> simp [ElemKind.Fits, ElemKind.width, X86.Width.bits] at hf <;> omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    show (1 : Word).toNat % 64 = 1 from rfl, show (1 : Word).toNat = 1 from rfl,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, show x.toNat * 2 ^ 1 = 2 * x.toNat by omega,
    Rt.Proof.testBit_two_mul, Rt.Proof.testBit_two_mul_add_one]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have h1f : (1 : Nat).testBit (k + 1) = false := by
      rw [Nat.testBit_lt_two_pow]
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ k + 1 by omega)
      omega
    simp [h1f]

theorem listRel_arrElemRel_u32_of_u8 {addresses : AddressMap} {vs : List RVal} {xs : List Word}
    (h : ListRel (arrElemRel addresses (.packed .w8)) vs xs) :
    ListRel (arrElemRel addresses (.packed .w32)) vs xs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (arrElemRel_u32_of_u8 hv) ih

theorem listRel_arrElemRel_boxed_of_packed {addresses : AddressMap} {pw : X86.Width}
    {vs : List RVal} {xs : List Word}
    (h : ListRel (arrElemRel addresses (.packed pw)) vs xs) :
    ListRel (arrElemRel addresses .boxed) vs (xs.map fun (x : Word) => (x <<< 1) ||| 1) := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (arrElemRel_boxed_of_packed hv) ih

theorem listRel_arrElemRel_packed_nonloc {addresses : AddressMap} {pw : X86.Width}
    {vs : List RVal} {xs : List Word}
    (h : ListRel (arrElemRel addresses (.packed pw)) vs xs) :
    ∀ v ∈ vs, ∀ l, v ≠ .loc l := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons hv _ ih =>
    intro v hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hv.1
    · exact ih v hm'

theorem listRel_arrElemRel_packed_incList {addresses : AddressMap} {pw : X86.Width}
    {vs : List RVal} {xs : List Word} {heap : Heap}
    (h : ListRel (arrElemRel addresses (.packed pw)) vs xs) :
    Own.Plain.incList heap vs = some heap := by
  induction h with
  | nil => rfl
  | @cons v _ _ _ hv _ ih =>
    have hinc1 : Own.Rc.inc heap v 1 = some heap := by
      cases v with
      | loc l => exact absurd rfl (hv.1 l)
      | lit _ | ctor0 _ | erased => rfl
    simp [Own.Plain.incList, hinc1, ih]

theorem listRel_arrElemRel_packed_refsIn {addresses : AddressMap} {pw : X86.Width}
    {vs : List RVal} {xs : List Word}
    (h : ListRel (arrElemRel addresses (.packed pw)) vs xs) (l : Nat) :
    refsIn l vs = 0 :=
  arrElemRel_packed_refsIn h l

/-- Any non-location value with a machine word has its low tag bit set (`tnz w 1 = true`). -/
theorem valueWord_nonloc_odd {addresses : AddressMap} {v : RVal} {w : Word}
    (hw : valueWord addresses v = some w) (hnl : ∀ l, v ≠ .loc l) :
    Cond.holds .tnz .w64 w 1 = true := by
  have hbit : w &&& 1 = 1 := by
    cases v with
    | loc l => exact absurd rfl (hnl l)
    | lit lit =>
      cases lit with
      | nat n =>
        simp only [valueWord, Rt.natWord] at hw
        split at hw
        · cases hw
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, u64_toNat_ofNat_lt (by unfold Rt.natLimit at *; omega)]
          omega
        · cases hw
      | str _ => simp [valueWord] at hw
    | ctor0 c =>
      simp only [valueWord] at hw
      split at hw
      · cases hw
        unfold Rt.ctor0Word
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, u64_toNat_ofNat_lt (by
            have : c.tag ≤ Rt.maxTag := by simp_all
            unfold Rt.maxTag at this; omega)]
        omega
      · cases hw
    | erased => simp only [valueWord, Option.some.injEq] at hw; subst hw; decide
  simp [Cond.holds, Width.truncate, Width.mask, hbit]
  decide

/-- Empty array immediate `.ctor0 (Fir.arrInfo 0)` has `valueWord = some 1`. -/
theorem valueWord_emptyArr (addresses : AddressMap) :
    valueWord addresses (.ctor0 (Fir.arrInfo 0)) = some 1 := by
  simp [valueWord, Fir.arrInfo, Fir.CtorInfo.arity, Rt.maxTag, Rt.ctor0Word]

/-- Untagging a `Nat` literal word `valueWord addresses (.lit (.nat n)) = some w` via `shr w 1`
recovers `UInt64.ofNat n` with `n < 2^63`. -/
theorem valueWord_nat_shr1 {addresses : AddressMap} {n : Nat} {w : Word}
    (hw : valueWord addresses (.lit (.nat n)) = some w) :
    n < Rt.natLimit ∧ w = UInt64.ofNat (2 * n + 1) ∧
      BinOp.eval .shr .w64 w (UInt64.ofNat 1) = some (UInt64.ofNat n) := by
  simp only [valueWord] at hw
  have hlt : n < Rt.natLimit := Rt.Proof.natWord_lt hw
  have hwn : w = UInt64.ofNat (2 * n + 1) := by
    have hof := Rt.Proof.natWord_of_lt hlt
    rw [hof] at hw
    exact (Option.some.inj hw).symm
  refine ⟨hlt, hwn, ?_⟩
  subst hwn
  simp only [BinOp.eval, w64_trunc, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight,
    show (UInt64.ofNat 1 &&& shiftMask .w64).toNat % 64 = 1 by decide,
    Nat.shiftRight_eq_div_pow]
  unfold Rt.natLimit at hlt
  rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
  omega

/-- Retagging an array length `n ≤ ElemKind.boxed.maxCap` via `(n <<< 1) ||| 1` produces the exact
`Nat` immediate `UInt64.ofNat (2 * n + 1)`. -/
theorem retag_size_eval (addresses : AddressMap) {n : Nat} (hn : n ≤ ElemKind.boxed.maxCap) :
    BinOp.eval .shl .w64 (UInt64.ofNat n) (UInt64.ofNat 1) = some (UInt64.ofNat (2 * n)) ∧
    BinOp.eval .or .w64 (UInt64.ofNat (2 * n)) (UInt64.ofNat 1) = some (UInt64.ofNat (2 * n + 1)) ∧
    valueWord addresses (.lit (.nat n)) = some (UInt64.ofNat (2 * n + 1)) := by
  have hmc := ElemKind.boxed.maxCap_lt
  have hlt : n < 2 ^ 63 := by omega
  refine ⟨?_, ?_, by simpa [valueWord] using Rt.Proof.natWord_of_lt hlt⟩
  · rw [binOp_shl64 n 1 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq]
    congr 2; omega
  · simp only [BinOp.eval, w64_trunc, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, u64_toNat_ofNat_lt (by omega), show (UInt64.ofNat 1 : Word).toNat = 1 from rfl,
      u64_toNat_ofNat_lt (by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Rt.Proof.testBit_two_mul, Rt.Proof.testBit_two_mul_add_one]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : (1 : Nat).testBit (k + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 2 ^ (k + 1) ≥ 2 := by
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ k + 1 by omega)
          simpa using this
        rw [Nat.div_eq_of_lt (by omega)]; rfl
      simp [h1]

/-- Update the kind of slot `idx` in `slots`. -/
def setSlot (slots : List Slot) (idx : Nat) (slot : Slot) (kind : SlotKind) : List Slot :=
  slots.set idx { slot with kind }

theorem setSlot_mem_cases {heap : Heap} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external current frames
      context base bump limit slots lists)
    {idx : Nat} {slot : Slot} (hidx : slots[idx]? = some slot) {kind : SlotKind}
    {s : Slot} (hs : s ∈ setSlot slots idx slot kind) :
    s = { slot with kind } ∨ (s ∈ slots ∧ s.address ≠ slot.address) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hlt : j < slots.length := by simpa [setSlot] using hj
  by_cases hje : j = idx
  · subst hje
    left; simp [setSlot]
  · right
    have hsi : (setSlot slots idx slot kind)[j]'hj = slots[j]'hlt := by
      simp [setSlot, List.getElem_set_ne (Ne.symm hje)]
    rw [hsi]
    refine ⟨List.getElem_mem hlt, fun heq => ?_⟩
    exact hje (h.slots_eq_of_address (List.getElem?_eq_getElem hlt) hidx heq)

theorem setSlot_mem_self {slots : List Slot} {idx : Nat} {slot : Slot} {kind : SlotKind}
    (hidx : slots[idx]? = some slot) :
    { slot with kind } ∈ setSlot slots idx slot kind := by
  have hlt : idx < slots.length := (List.getElem?_eq_some_iff.mp hidx).1
  have : (setSlot slots idx slot kind)[idx]'(by simpa [setSlot] using hlt) = { slot with kind } := by
    simp [setSlot]
  rw [← this]; exact List.getElem_mem _

theorem setSlot_mem_other {slots : List Slot} {idx : Nat} {slot : Slot} {kind : SlotKind}
    (hidx : slots[idx]? = some slot) {s : Slot} (hs : s ∈ slots) (hne : s ≠ slot) :
    s ∈ setSlot slots idx slot kind := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hje : j ≠ idx := fun heq => by
    subst heq
    have := (List.getElem?_eq_getElem hj).symm.trans hidx
    exact hne (Option.some.inj this)
  have hge : (setSlot slots idx slot kind)[j]'(by simpa [setSlot] using hj) = slots[j]'hj := by
    simp [setSlot, List.getElem_set_ne (Ne.symm hje)]
  rw [← hge]; exact List.getElem_mem _

/-! ## Section 2: `CountWords` disjointness over `UnifiedAllocatorReady` -/

theorem UnifiedAllocatorReady.val_word_ptr_fit
    {heap : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    {v : RVal} {w : Word} (hw : valueWord addresses v = some w) (hdup : CanDup heap v)
    (hptr : Cond.holds .tnz .w64 w 1 = false) :
    ∃ l refs body slot, v = .loc l ∧ heap.cell? l = some (.live refs .dyn body) ∧
      slot ∈ slots ∧ slot.kind = .live l ∧ slot.address = w ∧
      UnifiedLiveCell addresses mem w refs slot.cls body := by
  cases v with
  | loc l =>
    have hdy : 0 < dynCount heap l := hdup
    cases hc : heap.cell? l with
    | none => simp [dynCount, hc] at hdy
    | some c =>
      cases c with
      | dead => simp [dynCount, hc] at hdy
      | live rc mode body =>
        cases mode with
        | static => simp [dynCount, hc] at hdy
        | dyn =>
          obtain ⟨_, slot, hsm, hsk, ha, hcell⟩ := h.idle.live_slot hc
          have hweq : w = slot.address := Option.some.inj (hw.symm.trans ha)
          subst hweq
          exact ⟨l, rc, body, slot, rfl, hc, hsm, hsk, rfl, hcell⟩
  | lit _ | ctor0 _ | erased =>
    have hodd := valueWord_nonloc_odd hw (fun _ hc => by cases hc)
    rw [hodd] at hptr; cases hptr

/-- Any odd word (`w.toNat % 2 = 1`) representing a live/duplicable value cannot be `.loc l`,
since all live heap cell addresses are 8-byte aligned (even). -/
theorem UnifiedAllocatorReady.val_odd_nonloc
    {heap : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    {v : RVal} {w : Word} (hw : valueWord addresses v = some w) (hdup : CanDup heap v)
    (hodd : w.toNat % 2 = 1) :
    ∀ l, v ≠ .loc l := by
  intro l hvl
  subst hvl
  have hdy : 0 < dynCount heap l := hdup
  cases hc : heap.cell? l with
  | none => simp [dynCount, hc] at hdy
  | some c =>
    cases c with
    | dead => simp [dynCount, hc] at hdy
    | live rc mode body =>
      cases mode with
      | static => simp [dynCount, hc] at hdy
      | dyn =>
        obtain ⟨_, slot, _, _, ha, hcell⟩ := h.idle.live_slot hc
        have hweq : w = slot.address := Option.some.inj (hw.symm.trans ha)
        subst hweq
        have hpb := hcell.pointer_branch
        have ht : Cond.holds .tnz .w64 slot.address 1 = true := by
          have hbit : slot.address &&& 1 = 1 := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
            exact hodd
          simp [Cond.holds, Width.truncate, Width.mask, hbit]
          decide
        rw [ht] at hpb; cases hpb

theorem UnifiedAllocatorReady.arrElemRel_of_maskU8
    {heap : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    {v : RVal} {w : Word} (hw : valueWord addresses v = some w) (hdup : CanDup heap v)
    (hmask : (w &&& maskNotU8) = 1) :
    arrElemRel addresses (.packed .w8) v (w >>> 1) ∧
    (∀ l, v ≠ .loc l) ∧
    Own.Rc.inc heap v 1 = some heap := by
  obtain ⟨hmod, hlt⟩ := (maskNotU8_eq_one_iff w).mp hmask
  have hnl := h.val_odd_nonloc hw hdup hmod
  obtain ⟨_, hshr, hretag⟩ := packed_shr1_retag hmod
  have hfits : ElemKind.Fits (.packed .w8) (w >>> 1) := by
    simp only [ElemKind.Fits, ElemKind.width, X86.Width.bits]
    omega
  have hinc : Own.Rc.inc heap v 1 = some heap := by
    cases v with
    | loc l => exact absurd rfl (hnl l)
    | lit _ | ctor0 _ | erased => rfl
  exact ⟨⟨hnl, hfits, by rw [hretag]; exact hw⟩, hnl, hinc⟩

theorem UnifiedAllocatorReady.arrElemRel_of_maskU32
    {heap : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    {v : RVal} {w : Word} (hw : valueWord addresses v = some w) (hdup : CanDup heap v)
    (hmask : (w &&& maskNotU32) = 1) :
    arrElemRel addresses (.packed .w32) v (w >>> 1) ∧
    (∀ l, v ≠ .loc l) ∧
    Own.Rc.inc heap v 1 = some heap := by
  obtain ⟨hmod, hlt⟩ := (maskNotU32_eq_one_iff w).mp hmask
  have hnl := h.val_odd_nonloc hw hdup hmod
  obtain ⟨_, hshr, hretag⟩ := packed_shr1_retag hmod
  have hfits : ElemKind.Fits (.packed .w32) (w >>> 1) := by
    simp only [ElemKind.Fits, ElemKind.width, X86.Width.bits]
    omega
  have hinc : Own.Rc.inc heap v 1 = some heap := by
    cases v with
    | loc l => exact absurd rfl (hnl l)
    | lit _ | ctor0 _ | erased => rfl
  exact ⟨⟨hnl, hfits, by rw [hretag]; exact hw⟩, hnl, hinc⟩

theorem listRel_len {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem listRel_get {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : ∀ i (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i] := by
  induction h with
  | nil => intro i hx; cases hx
  | cons h0 _ ih =>
    intro i hx hy
    cases i with
    | zero => exact h0
    | succ k => exact ih k (by simp at hx; omega) (by simp at hy; omega)

theorem UnifiedAllocatorReady.listRel_hptr
    {heap : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    {vs : List RVal} {ws : List Word}
    (hrel : ListRel (fun v w => valueWord addresses v = some w) vs ws)
    (hdup : ∀ v ∈ vs, CanDup heap v) :
    ∀ y ∈ ws, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64 := by
  intro y hy hptr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hjv : j < vs.length := by rw [listRel_len hrel]; exact hj
  have hvw := listRel_get hrel j hjv hj
  obtain ⟨_, _, _, _, _, _, _, _, _, hcell⟩ :=
    h.val_word_ptr_fit hvw (hdup _ (List.getElem_mem hjv)) hptr
  have hfit := hcell.fit
  have h16 := hcell.classBytes_ge_16
  omega

theorem UnifiedAllocatorReady.listRel_countWords_apart
    {heap : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    {vs : List RVal} {ws : List Word}
    (hrel : ListRel (fun v w => valueWord addresses v = some w) vs ws)
    (hdup : ∀ v ∈ vs, CanDup heap v) :
    (∀ y, CountWords ws y → ¬ AllocBytes context lists y) ∧
    (∀ (s : Slot) (la : Nat), s ∈ slots → s.kind = .live la → (∀ v ∈ vs, v ≠ .loc la) →
      ∀ y, CountWords ws y → ¬ CellBytes s.address s.cls y) := by
  have hslot : ∀ y, CountWords ws y →
      ∃ l slot, .loc l ∈ vs ∧ slot ∈ slots ∧ slot.kind = .live l ∧
        slot.address.toNat + 4 ≤ y ∧ y < slot.address.toNat + 8 := by
    intro y ⟨x, hx, hptr, hy1, hy2⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjv : j < vs.length := by rw [listRel_len hrel]; exact hj
    have hvw := listRel_get hrel j hjv hj
    obtain ⟨l, _, _, slot, hvl, _, hsm, hsk, hsa, _⟩ :=
      h.val_word_ptr_fit hvw (hdup _ (List.getElem_mem hjv)) hptr
    exact ⟨l, slot, hvl ▸ List.getElem_mem hjv, hsm, hsk, by rw [hsa]; exact hy1, by rw [hsa]; exact hy2⟩
  refine ⟨?_, ?_⟩
  · intro y hy hal
    obtain ⟨_, slot, _, hsm, hsk, hy1, hy2⟩ := hslot y hy
    have halloc := h.idle.slot_allocated hsm (by rw [hsk]; intro hc; cases hc)
    have h16 := h.idle.slot_bytes_pos hsm
    exact halloc.not_allocBytes h.toArrayAllocator y (by omega) (by omega) hal
  · intro sa la hsa hska hne y hy hcb
    obtain ⟨l, slot, hmem, hsm, hsk, hy1, hy2⟩ := hslot y hy
    have hlne : l ≠ la := fun heq => hne (.loc l) hmem (by rw [heq])
    have hdisj := h.idle.live_disjoint hsm hsa hsk hska hlne
    have h8 := h.idle.slot_bytes_pos hsm
    unfold CellBytes at hcb
    omega

/-! ## Section 3: `Procs.inc` and `Ops.incs` over `UnifiedAllocatorReady` -/

private theorem inc_step_fail {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some Procs.inc)
    {mem : Memory} {ctx w : Word}
    (hptr : Cond.holds .tnz .w64 w 1 = false)
    (hcnt : loadWord mem .w32 .zero (w + 4) = some (UInt64.ofNat (maxCount - 1)))
    (hpos : Cond.holds .slt .w32 (UInt64.ofNat (maxCount - 1)) 0 = false)
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := incEnv w } :: rest))
      clock (.resource .heap) := by
  have heq : Cond.holds .eq .w32 (UInt64.ofNat (maxCount - 1)) (UInt64.ofNat (maxCount - 1)) = true := by
    simp [Cond.holds]
  have hrun : Sem.Star (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := incEnv w } :: rest)) 0
      (State.mk mem ctx (Frame.mk fn 4 0 ((incEnv w).insert 1 (UInt64.ofNat (maxCount - 1))) [] :: rest)) := by
    unfold incEnv
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hptr
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by decide) rfl
      (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hcnt) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hpos
      (evalArgs_nil _) rfl rfl ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heq
      (evalArgs_nil _) rfl rfl (.refl _)
  exact Sem.Reaches.star hrun (reaches_fail (lbl := 4) (pos := 0) hfn rfl rfl rfl)

/-- **`Procs.inc` over `UnifiedAllocatorReady`**: incrementing any live/immediate value either
updates the count word cleanly (preserving `UnifiedAllocatorReady`, `ProtectedFrame`, and
matching `Own.Rc.inc H v 1`), or halts with `.resource .heap` when the cell's refcount is
saturated at `maxCount`. -/
theorem UnifiedAllocatorReady.inc_or_fails {P : Program} {fn : FunId}
    (hfn : P.funcs[fn]? = some Procs.inc)
    {heap : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    {v : RVal} {w : Word} (hw : valueWord addresses v = some w) (hdup : CanDup heap v) :
    (∃ heap' mem',
      Own.Rc.inc heap v 1 = some heap' ∧
      IncStep mem w mem' ∧
      UnifiedAllocatorReady heap' addresses mem' (fun l => external l + refsIn l [v])
        context base bump limit slots lists ∧
      ProtectedFrame mem mem' context base bump ∧
      Returns0 P fn (incEnv w) mem context 0 mem') ∨
    (∀ (rest : List Frame) (clock : Nat),
      Sem.Reaches (semStep P)
        (State.mk mem context ({ fn, label := 0, pos := 0, env := incEnv w } :: rest))
        clock (.resource .heap)) := by
  by_cases hnl : ∀ l, v ≠ RVal.loc l
  · have hodd := valueWord_nonloc_odd hw hnl
    have hincStep : IncStep mem w mem := Or.inl ⟨hodd, rfl⟩
    have hincH : Own.Rc.inc heap v 1 = some heap := by
      cases v with
      | loc l => exact absurd rfl (hnl l)
      | lit _ | ctor0 _ | erased => rfl
    have hext : (fun l => external l + refsIn l [v]) = external := by
      funext l
      cases v with
      | loc k => exact absurd rfl (hnl k)
      | lit _ | ctor0 _ | erased => simp [refsIn]
    exact Or.inl ⟨heap, mem, hincH, hincStep, h.congr_external hext.symm,
      ProtectedFrame.refl mem context base bump, inc_returns hfn hincStep⟩
  · have hloc : ∃ l, v = RVal.loc l := by
      cases v with
      | loc l => exact ⟨l, rfl⟩
      | lit _ => exact absurd (fun _ hc => by cases hc) hnl
      | ctor0 _ => exact absurd (fun _ hc => by cases hc) hnl
      | erased => exact absurd (fun _ hc => by cases hc) hnl
    obtain ⟨l, rfl⟩ := hloc
    have hdy : 0 < dynCount heap l := hdup
    cases hc : heap.cell? l with
    | none => simp [dynCount, hc] at hdy
    | some c =>
      cases c with
      | dead => simp [dynCount, hc] at hdy
      | live rc mode body =>
        cases mode with
        | static => simp [dynCount, hc] at hdy
        | dyn =>
          obtain ⟨_, slot, hsm, hsk, ha, hcell⟩ := h.idle.live_slot hc
          have hweq : w = slot.address := Option.some.inj (hw.symm.trans ha)
          subst hweq
          have hpos := hcell.positive
          have hmax := hcell.bounded
          by_cases hsat : rc = maxCount
          · subst hsat
            exact Or.inr (inc_step_fail hfn hcell.pointer_branch hcell.count_load hcell.rc_not_slt_zero)
          · have hlt : rc < maxCount := by omega
            have h16 := hcell.classBytes_ge_16
            have hfit := hcell.fit
            have hb32 : (2 : Nat) ^ X86.Width.w32.bits = 2 ^ 32 := rfl
            have hne : Cond.holds .eq .w32 (UInt64.ofNat (rc - 1)) (UInt64.ofNat (maxCount - 1)) = false := by
              rw [cond_eq_ofNat .w32 (by unfold maxCount at hlt; rw [hb32]; omega)
                (by unfold maxCount; rw [hb32]; omega)]
              simp; omega
            have hadd : BinOp.eval .add .w32 (UInt64.ofNat (rc - 1)) 1 = some (UInt64.ofNat rc) := by
              rw [show (1 : Word) = UInt64.ofNat 1 from rfl,
                binOp_add_ofNat .w32 (by unfold maxCount at hlt; rw [hb32]; omega)]
              congr 2; omega
            let mem' := storeCount mem slot.address (UInt64.ofNat rc)
            have hwr : mem.write? .w32 (slot.address + 4) (UInt64.ofNat rc) = .ok mem' :=
              write?_ok (fun j hj => by
                have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
                rw [cell_offset4]; exact (hcell.access (4 + j) (by omega)).2)
            have hincStep : IncStep mem slot.address mem' :=
              Or.inr (Or.inr ⟨UInt64.ofNat (rc - 1), UInt64.ofNat rc, hcell.pointer_branch,
                hcell.count_load, hcell.rc_not_slt_zero, hne, hadd, hwr⟩)
            let heap' := setCell heap l (.live (rc + 1) .dyn body)
            have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
            have hincH : Own.Rc.inc heap (.loc l) 1 = some heap' := by
              simp [Own.Rc.inc, Own.Rc.changeCount, hc, heap']; omega
            have hfr := storeCount_frame mem slot.address (UInt64.ofNat rc) (by omega)
            have hmf : MemFrame mem mem' (Span (slot.address.toNat + 4) 4) :=
              ⟨hfr.readable, hfr.writable, fun a ha' => hfr.outside a (by unfold Span at ha'; omega)⟩
            have hprot : ProtectedFrame mem mem' context base bump := by
              have hv := h.idle.slot_valid slot hsm
              have hb := h.idle.bounds
              have hcf := h.idle.context_fit
              have hcb := h.idle.context_before
              have hcl := h.idle.context_lower
              have h4a : (slot.address + 4).toNat = slot.address.toNat + 4 := countAddress (by omega)
              refine ⟨hfr.readable, hfr.writable, fun a ha' _ => hfr.outside a ?_⟩
              rcases ha' with ha' | ha' <;> omega
            have hdisj_other : ∀ s ∈ slots, s.address ≠ slot.address →
                ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
                  ¬ Span (slot.address.toNat + 4) 4 k := by
              intro s hs hne' k hk1 hk2 hsp
              unfold Span at hsp
              rcases h.idle.slot_disjoint_of_ne hs hsm hne' with hd | hd <;> omega
            have hidle' : UnifiedReleaseInvariant heap' addresses mem'
                (fun k => external k + refsIn k [.loc l]) none [] context base bump limit slots lists := by
              refine {
                balance := fun k => by
                  have hbk := h.idle.balance k
                  have hedge : edgeCount heap' k = edgeCount heap k :=
                    Own.Rc.edgeCount_set_count hc k
                  simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                    List.flatten_nil, refsIn, Nat.add_zero] at hbk ⊢
                  rw [hedge]
                  by_cases hkl : k = l
                  · subst hkl
                    have hdk : dynCount heap' k = rc + 1 := by
                      simp [heap', dynCount, Own.Rc.setCell_cell heap k _ hl k]
                    have hdk0 : dynCount heap k = rc := by simp [dynCount, hc]
                    rw [hdk]; rw [hdk0] at hbk; simp; omega
                  · have hne' : ¬ l = k := Ne.symm hkl
                    have hne'' : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hkl rfl
                    have hdk : dynCount heap' k = dynCount heap k := by
                      simp [heap', dynCount, Own.Rc.setCell_cell heap l _ hl k, hne']
                    rw [hdk]; simp [hne'']; omega
                fields_live := fun loc r b child hcl hmem => by
                  rw [Own.Rc.setCell_cell heap l _ hl loc] at hcl
                  by_cases hloc : l = loc
                  · subst hloc
                    simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl
                    rcases hcl with ⟨_, _, rfl⟩
                    obtain ⟨cr, cb, hch⟩ := h.idle.fields_live l rc body child hc hmem
                    by_cases hcl' : l = child
                    · subst hcl'; exact ⟨rc + 1, body, by simp [heap', Own.Rc.setCell_cell heap l _ hl l]⟩
                    · exact ⟨cr, cb, by simp [heap', Own.Rc.setCell_cell heap l _ hl child, hcl', hch]⟩
                  · simp only [hloc, ↓reduceIte] at hcl
                    obtain ⟨cr, cb, hch⟩ := h.idle.fields_live loc r b child hcl hmem
                    by_cases hcl' : l = child
                    · subst hcl'; exact ⟨rc + 1, body, by simp [heap', Own.Rc.setCell_cell heap l _ hl l]⟩
                    · exact ⟨cr, cb, by simp [heap', Own.Rc.setCell_cell heap l _ hl child, hcl', hch]⟩
                bounds := h.idle.bounds
                slot_valid := h.idle.slot_valid
                slot_disjoint := h.idle.slot_disjoint
                slot_accounted := h.idle.slot_accounted
                slot_live := fun s hs loc hlk => by
                  obtain ⟨r, b, hcl, hal, hlc⟩ := h.idle.slot_live s hs loc hlk
                  by_cases hloc : l = loc
                  · subst hloc
                    have hsEq : s = slot := h.idle.slot_unique_by_address hs hsm (Option.some.inj (hal.symm.trans ha))
                    subst hsEq; rw [hc] at hcl; cases hcl
                    exact ⟨rc + 1, body, by simp [heap', Own.Rc.setCell_cell heap l _ hl l], ha,
                      by simpa [mem'] using hlc.withCount (refs' := rc + 1) (by omega) (by omega)⟩
                  · have hne' : s.address ≠ slot.address := fun heq => by
                      have hsEq := h.idle.slot_unique_by_address hs hsm heq
                      subst hsEq; rw [hlk] at hsk; cases hsk; exact hloc rfl
                    exact ⟨r, b, by simp [heap', Own.Rc.setCell_cell heap l _ hl loc, hloc, hcl], hal,
                      hlc.frame hmf (hdisj_other s hs hne')⟩
                placed := fun loc r m b hcl => by
                  rw [Own.Rc.setCell_cell heap l _ hl loc] at hcl
                  by_cases hloc : l = loc
                  · subst hloc; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl
                    exact ⟨hcl.2.1.symm, slot, hsm, hsk⟩
                  · simp only [hloc, ↓reduceIte] at hcl; exact h.idle.placed loc r m b hcl
                slot_pending := fun s hs loc suf pred hpk => by
                  have hd := h.idle.slot_pending s hs loc suf pred hpk
                  have hne' : l ≠ loc := fun e => by subst e; rw [hc] at hd; cases hd
                  simp [heap', Own.Rc.setCell_cell heap l _ hl loc, hne', hd]
                cursors := trivial
                cursor_distinct := List.nodup_nil
                cursors_placed := fun _ _ _ heq => by simp at heq
                pending_exact := h.idle.pending_exact
                free_exact := h.idle.free_exact
                free_distinct := h.idle.free_distinct
                free_placed := h.idle.free_placed
                free_chains := h.idle.freeChains_frame hmf (fun s hs hfk k hk1 hk2 hsp => by
                  have hne' : s.address ≠ slot.address := fun e => by
                    have := h.idle.slot_unique_by_address hs hsm e
                    subst this; rw [hfk] at hsk; cases hsk
                  exact hdisj_other s hs hne' k hk1 (by have := h.idle.slot_bytes_pos hs; omega) hsp)
                free_heads := h.idle.freeHeads_frame hmf (fun k hk1 hk2 hsp => by
                  unfold Span at hsp
                  have hv := h.idle.slot_valid slot hsm
                  have hcb := h.idle.context_before; omega)
                head_writable := fun c hc1 hc2 j hj => by
                  rw [hfr.writable]; exact h.idle.head_writable c hc1 hc2 j hj
                context_lower := h.idle.context_lower
                context_fit := h.idle.context_fit
                context_before := h.idle.context_before
              }
            exact Or.inl ⟨heap', mem', hincH, hincStep, h.after_protected hprot hidle', hprot,
              inc_returns hfn hincStep⟩

private theorem incs_loop_fails {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (incs t)) (hinc : P.funcs[t.inc]? = some Procs.inc)
    {ctx a : Word} {hi : Nat} (hfit : a.toNat + (arrayPayloadOffset + 8 * hi) < 2 ^ 63) :
    ∀ (zs : List Word) (j : Nat) (m : Memory) (e : Env), j + zs.length = hi →
      e[0]? = some a → e[2]? = some (UInt64.ofNat hi) → e[3]? = some (UInt64.ofNat j) →
      ElemsAt m a .boxed j zs →
      ∀ (pre : List Word) (z : Word) (suf : List Word) (m1 : Memory),
        zs = pre ++ z :: suf → IncAll m pre m1 →
        (∀ y ∈ pre, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64) →
        (∀ x, CountWords pre x → ¬ ElemRange a .boxed j hi x) →
        (∀ rest clock, Sem.Reaches (semStep P)
          (State.mk m1 ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
          clock (.resource .heap)) →
        ∀ (rest : List Frame) (clock : Nat),
          Sem.Reaches (semStep P)
            (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest))
            (clock + 2 * pre.length + 1) (.resource .heap) := by
  intro zs
  induction zs with
  | nil =>
    intro _ _ _ _ _ _ _ _ pre _ _ _ hsplit; cases pre <;> simp at hsplit
  | cons y ys ih =>
    intro j m e hj h0 h2 h3 hel pre z suf m1 hsplit hpre hptr hcw hfail rest clock
    have hjh : j < hi := by simp at hj; omega
    have hhi : hi < 2 ^ 60 := by unfold arrayPayloadOffset at hfit; omega
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat hi) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjh
    have hy0 : ValAt m (elemAddr a .boxed j) .w64 y := by
      have := hel 0 (by simp); simpa using this
    have hload : loadWord m .w64 .zero (elemAddr a .boxed j) = some y :=
      hy0.load (ElemKind.boxed_fits y)
    have hb : arrayPayloadOffset + ElemKind.boxed.bytes * j < 2 ^ 64 := by
      show arrayPayloadOffset + 8 * j < 2 ^ 64
      unfold arrayPayloadOffset at hfit ⊢; omega
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      cases hpre
      have hstep : Sem.Star (semStep P)
          (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) 0
          (State.mk m ctx ({ fn, label := 2, pos := 1, env := e.insert 4 y } :: rest)) := by
        refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
          (evalArgs_nil _) rfl rfl ?_
        exact star_assign hfn rfl (by body_pos) rfl
          (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup) hb) hload) (.refl _)
      have hcall := reaches_call (lbl := 2) (pos := 1) (env := e.insert 4 y) (rest := rest) (k := clock)
        hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hinc rfl (hfail _ clock)
      simpa using Sem.Reaches.star hstep hcall
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      cases hpre with
      | cons hstep1 hrest =>
      rename_i m_mid
      have hfr1 : MemFrame m m_mid (CountWords [y]) :=
        (IncAll.cons hstep1 (IncAll.nil m_mid)).frame (fun x hx hp => hptr x (by simp at hx; simp [hx]) hp)
      have hj' : j + 1 + (ps ++ z :: suf).length = hi := by
        simp only [List.length_cons] at hj; omega
      have hel1 : ElemsAt m_mid a .boxed (j + 1) (ps ++ z :: suf) := by
        intro q hq
        have hold := hel (q + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at hold
        rw [show j + (q + 1) = j + 1 + q by omega] at hold
        have hpa : (elemAddr a .boxed (j + 1 + q)).toNat =
            a.toNat + (arrayPayloadOffset + 8 * (j + 1 + q)) := by
          show (a + UInt64.ofNat (arrayPayloadOffset + 8 * (j + 1 + q))).toNat = _
          exact addr_toNat (by
            have := Nat.mul_le_mul_left 8 (show j + 1 + q ≤ hi by omega)
            unfold arrayPayloadOffset at hfit ⊢; omega)
        have hm8 := Nat.mul_le_mul_left 8 (show j + 1 + q + 1 ≤ hi by omega)
        have hwb : ElemKind.boxed.width.bytes = 8 := rfl
        have hwb2 : X86.Width.w64.bytes = 8 := rfl
        exact hfr1.valAt hold (by rw [hpa]; unfold arrayPayloadOffset at hfit ⊢; omega)
          (fun x x1 x2 hx => by
            rw [hpa] at x1 x2
            apply hcw x (by obtain ⟨v, hv, hp, h1, h2⟩ := hx; exact ⟨v, by simp at hv; simp [hv], hp, h1, h2⟩)
            unfold ElemRange; simp only [ElemKind.boxed_bytes]
            refine ⟨?_, ?_⟩
            · have := Nat.mul_le_mul_left 8 (show j ≤ j + 1 + q by omega)
              unfold arrayPayloadOffset at x1 ⊢; omega
            · unfold arrayPayloadOffset at x2 ⊢; omega)
      have hnext := ih (j + 1) m_mid
        (((e.insert 4 y).insert 5 (UInt64.ofNat (j + 1))).insert 3 (UInt64.ofNat (j + 1)))
        hj' (by env_lookup) (by env_lookup) (by env_lookup) hel1
        ps z suf m1 rfl hrest
        (fun x hx hp => hptr x (by simp [hx]) hp)
        (fun x hx hr => by
          obtain ⟨v, hv, hp, h1, h2⟩ := hx
          apply hcw x ⟨v, by simp [hv], hp, h1, h2⟩
          unfold ElemRange at hr ⊢; simp only [ElemKind.boxed_bytes] at hr ⊢
          refine ⟨?_, hr.2⟩
          have := Nat.mul_le_mul_left 8 (show j ≤ j + 1 by omega)
          have := hr.1; unfold arrayPayloadOffset at this ⊢; omega)
        hfail rest clock
      have hiter : Sem.Star (semStep P)
          (State.mk m ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) 2
          (State.mk m_mid ctx (Frame.mk fn 1 0
            (((e.insert 4 y).insert 5 (UInt64.ofNat (j + 1))).insert 3 (UInt64.ofNat (j + 1))) [] :: rest)) := by
        refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
          (evalArgs_nil _) rfl rfl ?_
        refine star_assign hfn rfl (by body_pos) rfl
          (rhs_load_eval (elemAt_eval (by env_lookup) (by env_lookup) hb) hload) ?_
        refine star_call0_eq (c' := 1) hfn rfl (by body_pos) rfl
          (evalArgs1 (by arg_eval)) hinc rfl (inc_returns hinc hstep1) ?_ (by omega)
        refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
          (binOp_add64 j 1 (by omega))) ?_
        exact star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl (.refl _)
      have hcomb := Sem.Reaches.star hiter hnext
      simpa [List.length_cons, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb

/-- **`Own.Plain.incList` over `UnifiedAllocatorReady`**: incrementing a list of values `vs`
represented by `ys` either succeeds completely (updating `H` via `Own.Plain.incList`, building
`IncAll mem ys mem'`, and preserving `UnifiedAllocatorReady`), OR finds the first saturated
element so `Ops.incs` halts with `.resource .heap`. -/
theorem UnifiedAllocatorReady.incList_or_fails {P : Program} {t : Fns}
    (hincs : P.funcs[t.incs]? = some (incs t)) (hinc : P.funcs[t.inc]? = some Procs.inc) :
    ∀ (vs : List RVal) (ys : List Word)
      {heap : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
      {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word},
      UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists →
      ListRel (fun v w => valueWord addresses v = some w) vs ys →
      (∀ v ∈ vs, CanDup heap v) →
      (∃ heap' mem',
        Own.Plain.incList heap vs = some heap' ∧
        IncAll mem ys mem' ∧
        UnifiedAllocatorReady heap' addresses mem' (fun l => external l + refsIn l vs)
          context base bump limit slots lists ∧
        ProtectedFrame mem mem' context base bump) ∨
      (∃ pre z suf mem1,
        ys = pre ++ z :: suf ∧
        IncAll mem pre mem1 ∧
        (∀ y ∈ pre, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64) ∧
        (∀ x, CountWords pre x → ¬ AllocBytes context lists x) ∧
        (∀ (sa : Slot) (la : Nat), sa ∈ slots → sa.kind = .live la → (∀ v ∈ vs, v ≠ .loc la) →
          ∀ x, CountWords pre x → ¬ CellBytes sa.address sa.cls x) ∧
        ∀ rest clock,
          Sem.Reaches (semStep P)
            (State.mk mem1 context ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
            clock (.resource .heap)) := by
  intro vs
  induction vs with
  | nil =>
    intro ys _ _ mem external _ _ _ _ _ _ h hrel _
    cases hrel
    exact Or.inl ⟨_, mem, rfl, .nil mem,
      h.congr_external (by funext l; simp [refsIn]),
      ProtectedFrame.refl mem _ _ _⟩
  | cons v vs ih =>
    intro ys heap addresses mem external context base bump limit slots lists h hrel hdup
    cases hrel with
    | cons hv hrest =>
    rename_i y ys'
    rcases h.inc_or_fails hinc hv (hdup v List.mem_cons_self) with
      ⟨heap1, mem1, hinc1, hstep1, h1, hprot1, _⟩ | hfail1
    · have hdup1 : ∀ u ∈ vs, CanDup heap1 u := by
        intro u hu
        have hd0 := hdup u (List.mem_cons_of_mem _ hu)
        cases u with
        | loc k =>
          have hsb := Own.Rc.changeCount_sameBodies hinc1
          cases hc0 : heap.cell? k with
          | none => simp [CanDup, dynCount, hc0] at hd0
          | some c0 =>
            cases c0 with
            | dead => simp [CanDup, dynCount, hc0] at hd0
            | live rc0 m0 b0 =>
              cases m0 with
              | static => simp [CanDup, dynCount, hc0] at hd0
              | dyn =>
                have hbk := h1.idle.balance k
                cases hc1 : heap1.cell? k with
                | none =>
                  have h2 := hsb.2 k; simp [hc0, hc1, Own.Rc.body?] at h2
                | some c1 =>
                  cases c1 with
                  | dead =>
                    have h2 := hsb.2 k; simp [hc0, hc1, Own.Rc.body?] at h2
                  | live rc1 m1 b1 =>
                    obtain ⟨rfl, _, _, _, _, hcell1⟩ := h1.idle.live_slot hc1
                    have hp1 := hcell1.positive
                    simp [CanDup, dynCount, hc1]; exact hp1
        | lit _ | ctor0 _ | erased => trivial
      rcases ih ys' h1 hrest hdup1 with
        ⟨heap2, mem2, hinc2, hall2, h2, hprot2⟩ |
        ⟨pre, z, suf, memF, hsplit, hpre, hptrPre, halPre, hcbPre, hfail⟩
      · refine Or.inl ⟨heap2, mem2, by simp [Own.Plain.incList, hinc1, hinc2],
          .cons hstep1 hall2, h2.congr_external (by funext l; simp [refsIn]; omega),
          hprot1.trans hprot2⟩
      · have hyPtr := h.listRel_hptr (.cons hv hrest) hdup
        have ⟨hyAlloc, hyCell⟩ := h.listRel_countWords_apart (.cons hv hrest) hdup
        refine Or.inr ⟨y :: pre, z, suf, memF, by simp [hsplit], .cons hstep1 hpre,
          fun x hx hp => by
            rcases List.mem_cons.mp hx with hxy | hx'
            · rw [hxy] at hp ⊢; exact hyPtr y List.mem_cons_self hp
            · exact hptrPre x hx' hp,
          fun x hx => by
            obtain ⟨w, hw, hp, h1', h2'⟩ := hx
            rcases List.mem_cons.mp hw with hwy | hw'
            · rw [hwy] at hp h1' h2'; exact hyAlloc x ⟨y, List.mem_cons_self, hp, h1', h2'⟩
            · exact halPre x ⟨w, hw', hp, h1', h2'⟩,
          fun sa la hsa hska hne x hx => by
            obtain ⟨w, hw, hp, h1', h2'⟩ := hx
            rcases List.mem_cons.mp hw with hwy | hw'
            · rw [hwy] at hp h1' h2'; exact hyCell sa la hsa hska hne x ⟨y, List.mem_cons_self, hp, h1', h2'⟩
            · exact hcbPre sa la hsa hska (fun u hu => hne u (List.mem_cons_of_mem _ hu)) x
                ⟨w, hw', hp, h1', h2'⟩,
          hfail⟩
    · exact Or.inr ⟨[], y, ys', mem, rfl, .nil mem,
        fun _ hm => by simp at hm,
        fun _ ⟨_, hm, _⟩ => by simp at hm,
        fun _ _ _ _ _ _ ⟨_, hm, _⟩ => by simp at hm,
        hfail1⟩

/-- Lift a saturation failure from `incList_or_fails` to a `.resource .heap` trace of `Ops.incs`. -/
theorem incs_reaches_fail {P : Program} {t : Fns}
    (hincs : P.funcs[t.incs]? = some (incs t)) (hinc : P.funcs[t.inc]? = some Procs.inc)
    {mem mem1 : Memory} {ctx a : Word} {lo : Nat} {ys pre suf : List Word} {z : Word}
    (hfit : a.toNat + (arrayPayloadOffset + 8 * (lo + ys.length)) < 2 ^ 63)
    (hel : ElemsAt mem a .boxed lo ys)
    (hsplit : ys = pre ++ z :: suf) (hpre : IncAll mem pre mem1)
    (hptr : ∀ y ∈ pre, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ x, CountWords pre x → ¬ ElemRange a .boxed lo (lo + ys.length) x)
    (hfail : ∀ rest clock,
      Sem.Reaches (semStep P)
        (State.mk mem1 ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
        clock (.resource .heap))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx (Frame.mk t.incs 0 0 (incsEnv a lo (lo + ys.length)) [] :: rest))
      (clock + 2 * pre.length + 1) (.resource .heap) := by
  have hjump : Sem.Star (semStep P)
      (State.mk mem ctx (Frame.mk t.incs 0 0 (incsEnv a lo (lo + ys.length)) [] :: rest)) 0
      (State.mk mem ctx (Frame.mk t.incs 1 0
        ((incsEnv a lo (lo + ys.length)).insert 3 (UInt64.ofNat lo)) [] :: rest)) := by
    unfold incsEnv
    exact star_jump_fwd hincs rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl (.refl _)
  have hloop := incs_loop_fails hincs hinc hfit ys lo mem
    ((incsEnv a lo (lo + ys.length)).insert 3 (UInt64.ofNat lo)) rfl
    (by unfold incsEnv; env_lookup) (by unfold incsEnv; env_lookup) (by env_lookup)
    hel pre z suf mem1 hsplit hpre hptr hcw hfail rest clock
  simpa using Sem.Reaches.star hjump hloop

/-! ## Section 4: Unified slot updates (`AllocStep`, in-place reuse, and growth) -/

/-- General bridge installing a newly allocated cell (constructor OR boxed array) into
`UnifiedAllocatorReady` after an `AllocStep` (free-list pop or bump advance). -/
theorem UnifiedAllocatorReady.install_fresh_cell
    {heap : Heap} {addresses : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {context base bump bump' limit : Word}
    {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    (hHok : HeapOk heap)
    {body : Body} {b : Word} {cls' : Nat}
    (hstep : AllocStep bump lists cls' b bump' lists')
    (hcls1 : 1 ≤ cls') (hclsMax : cls' ≤ maxClass)
    (halloc' : ArrayAllocator mem' context base bump' limit lists')
    (hcell' : UnifiedLiveCell (placeAddr addresses heap.size b) mem' b 1 cls' body)
    (hfr : MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls' y))
    (hfieldsLive : ∀ child, .loc child ∈ body.fields →
      ∃ cr cb, heap.cell? child = some (.live cr .dyn cb))
    (hbal' : Balance (heap.alloc .rc body).2 external' []) :
    ∃ slots',
      UnifiedAllocatorReady (heap.alloc .rc body).2 (placeAddr addresses heap.size b)
        mem' external' context base bump' limit slots' lists' := by
  have hb := h.idle.bounds
  have hcf := h.idle.context_fit
  have hcb := h.idle.context_before
  have hcl := h.idle.context_lower
  have hcb8 : 8 ≤ classBytes cls' := by have := classWords_pos hcls1; unfold classBytes; omega
  let heap' := (heap.alloc .rc body).2
  let addrs' := placeAddr addresses heap.size b
  have hfields_live' : ∀ loc r bd child,
      heap'.cell? loc = some (.live r .dyn bd) → .loc child ∈ bd.fields →
      ∃ cr cb, heap'.cell? child = some (.live cr .dyn cb) := by
    intro loc r bd child hcl' hmem
    have hlt : loc < heap'.size := Own.Proof.cell?_some hcl'
    have hsz : heap'.size = heap.size + 1 := Own.Proof.alloc_size .rc heap body
    by_cases hold : loc < heap.size
    · rw [(Own.Proof.Ext.alloc .rc heap body).2 loc hold] at hcl'
      obtain ⟨cr, cb, hch⟩ := h.idle.fields_live loc r bd child hcl' hmem
      have hclt : child < heap.size := Own.Proof.cell?_some hch
      exact ⟨cr, cb, by rw [(Own.Proof.Ext.alloc .rc heap body).2 child hclt]; exact hch⟩
    · have hlocEq : loc = heap.size := by omega
      subst hlocEq
      rw [Own.Proof.alloc_cell .rc heap body] at hcl'
      simp only [Own.AllocPol.mode, Option.some.injEq, Cell.live.injEq] at hcl'
      rcases hcl' with ⟨_, _, rfl⟩
      obtain ⟨cr, cb, hch⟩ := hfieldsLive child hmem
      have hclt : child < heap.size := Own.Proof.cell?_some hch
      exact ⟨cr, cb, by rw [(Own.Proof.Ext.alloc .rc heap body).2 child hclt]; exact hch⟩
  have hlive_frame : ∀ (s : Slot) (loc : Nat), s ∈ slots → s.kind = .live loc →
      (s.address.toNat + classBytes s.cls ≤ b.toNat ∨ b.toNat + classBytes cls' ≤ s.address.toNat) →
      ∃ r bd, heap'.cell? loc = some (.live r .dyn bd) ∧
        addrs' loc = some s.address ∧
        UnifiedLiveCell addrs' mem' s.address r s.cls bd := by
    intro s loc hs hlk hdisjB
    obtain ⟨r, bd, hcl0, hal0, hlc0⟩ := h.idle.slot_live s hs loc hlk
    have hlocLt : loc < heap.size := Own.Proof.cell?_some hcl0
    have hbdOk := hHok loc r .dyn bd hcl0
    have hcongr : ∀ v ∈ bd.fields, valueWord addrs' v = valueWord addresses v := by
      intro v hv
      apply placeAddr_old
      cases v with
      | loc k =>
        have hk : k < loc := hbdOk.2.2.2.2 k hv
        show k < heap.size; omega
      | lit _ | ctor0 _ | erased => trivial
    have halloc_s := h.idle.slot_allocated hs (by rw [hlk]; intro hc; cases hc)
    refine ⟨r, bd, by rw [(Own.Proof.Ext.alloc .rc heap body).2 loc hlocLt]; exact hcl0,
      by simp [addrs', placeAddr, Nat.ne_of_lt hlocLt, hal0], ?_⟩
    exact (hlc0.map_congr hcongr).frame hfr (fun y hy1 hy2 ht => by
      rcases ht with hal | hcb'
      · exact halloc_s.not_allocBytes h.toArrayAllocator y hy1 hy2 hal
      · unfold CellBytes at hcb'; rcases hdisjB with hd | hd <;> omega)
  rcases hstep with ⟨hhead, hother, rfl⟩ | ⟨hempty, rfl, rfl, rfl⟩
  · -- Case 1: free-list pop (`lists cls' = b :: lists' cls'`)
    obtain ⟨slot, hsm, rfl, rfl, hfk⟩ := h.idle.free_placed cls' b (by rw [hhead]; exact List.mem_cons_self)
    obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hsm
    have hidx := List.getElem?_eq_getElem hidxLt
    let slots' := setSlot slots idx slots[idx] (.live heap.size)
    have hnodup := h.idle.free_distinct slots[idx].cls
    rw [hhead] at hnodup
    have hnotTail : slots[idx].address ∉ lists' slots[idx].cls := (List.nodup_cons.mp hnodup).1
    refine ⟨slots', {
      idle := {
        balance := by simpa [unifiedCursorTokens] using hbal'
        fields_live := hfields_live'
        bounds := h.idle.bounds
        slot_valid := fun s hs => by
          rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
          · exact h.idle.slot_valid slots[idx] hsm
          · exact h.idle.slot_valid s hso
        slot_disjoint := fun i j si sj hi hj hij => by
          have hlen : slots'.length = slots.length := by simp [slots', setSlot]
          have hilt : i < slots.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
          have hjlt : j < slots.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
          have hsi : si.address = slots[i].address ∧ si.cls = slots[i].cls := by
            have he := Option.some.inj ((List.getElem?_eq_getElem (by rw [hlen]; exact hilt)).symm.trans hi)
            rw [← he]; by_cases h1 : i = idx
            · subst h1; simp [slots', setSlot]
            · simp [slots', setSlot, List.getElem_set_ne (Ne.symm h1)]
          have hsj : sj.address = slots[j].address ∧ sj.cls = slots[j].cls := by
            have he := Option.some.inj ((List.getElem?_eq_getElem (by rw [hlen]; exact hjlt)).symm.trans hj)
            rw [← he]; by_cases h1 : j = idx
            · subst h1; simp [slots', setSlot]
            · simp [slots', setSlot, List.getElem_set_ne (Ne.symm h1)]
          rw [hsi.1, hsi.2, hsj.1, hsj.2]
          exact h.idle.slot_disjoint i j slots[i] slots[j]
            (List.getElem?_eq_getElem hilt) (List.getElem?_eq_getElem hjlt) hij
        slot_accounted := fun n hn1 hn2 => by
          obtain ⟨s, hso, h1, h2⟩ := h.idle.slot_accounted n hn1 hn2
          by_cases heq : s = slots[idx]
          · subst heq
            exact ⟨{ slots[idx] with kind := .live heap.size }, setSlot_mem_self hidx, h1, h2⟩
          · exact ⟨s, setSlot_mem_other hidx hso heq, h1, h2⟩
        slot_live := fun s hs loc hlk => by
          rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, hne⟩
          · simp only [SlotKind.live.injEq] at hlk; subst hlk
            exact ⟨1, body, by simpa [heap', Own.AllocPol.mode] using Own.Proof.alloc_cell .rc heap body,
              by simp [addrs', placeAddr], hcell'⟩
          · exact hlive_frame s loc hso hlk (h.idle.slot_disjoint_of_ne hso hsm hne)
        placed := fun loc r m bd hcl' => by
          have hlt : loc < heap'.size := Own.Proof.cell?_some hcl'
          have hsz : heap'.size = heap.size + 1 := Own.Proof.alloc_size .rc heap body
          by_cases hold : loc < heap.size
          · rw [(Own.Proof.Ext.alloc .rc heap body).2 loc hold] at hcl'
            obtain ⟨rfl, s, hso, hlk⟩ := h.idle.placed loc r m bd hcl'
            have hne : s ≠ slots[idx] := fun e => by subst e; rw [hfk] at hlk; cases hlk
            exact ⟨rfl, s, setSlot_mem_other hidx hso hne, hlk⟩
          · have hlocEq : loc = heap.size := by omega
            subst hlocEq
            rw [Own.Proof.alloc_cell .rc heap body] at hcl'
            simp only [Own.AllocPol.mode, Option.some.injEq, Cell.live.injEq] at hcl'
            exact ⟨hcl'.2.1.symm, { slots[idx] with kind := .live heap.size },
              setSlot_mem_self hidx, rfl⟩
        slot_pending := fun s hs loc suf pred hpk => by
          rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
          · cases hpk
          · have hd := h.idle.slot_pending s hso loc suf pred hpk
            have hlt : loc < heap.size := Own.Proof.cell?_some hd
            rw [(Own.Proof.Ext.alloc .rc heap body).2 loc hlt]; exact hd
        cursors := trivial
        cursor_distinct := List.nodup_nil
        cursors_placed := fun _ _ _ heq => by simp at heq
        pending_exact := fun s hs loc suf pred => by
          constructor
          · intro hpk
            rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
            · cases hpk
            · exact (h.idle.pending_exact s hso loc suf pred).mp hpk
          · rintro ⟨_, _, _, heq, _⟩; simp at heq
        free_exact := fun s hs => by
          rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, hne⟩
          · simp [hnotTail]
          · constructor
            · intro hfk'
              have hm := (h.idle.free_exact s hso).mp hfk'
              by_cases hce : s.cls = slots[idx].cls
              · rw [hce] at hm ⊢; rw [hhead] at hm
                rcases List.mem_cons.mp hm with heq | hm'
                · exact absurd heq hne
                · exact hm'
              · rw [hother s.cls hce]; exact hm
            · intro hm
              apply (h.idle.free_exact s hso).mpr
              by_cases hce : s.cls = slots[idx].cls
              · rw [hce] at hm ⊢; rw [hhead]; exact List.mem_cons_of_mem _ hm
              · rw [hother s.cls hce] at hm; exact hm
        free_distinct := halloc'.free_distinct
        free_placed := fun c a ha => by
          have haOld : a ∈ lists c := by
            by_cases hce : c = slots[idx].cls
            · subst hce; rw [hhead]; exact List.mem_cons_of_mem _ ha
            · rw [hother c hce] at ha; exact ha
          obtain ⟨s, hso, rfl, rfl, hfk'⟩ := h.idle.free_placed c a haOld
          have hne : s ≠ slots[idx] := fun e => by subst e; exact hnotTail ha
          exact ⟨s, setSlot_mem_other hidx hso hne, rfl, rfl, hfk'⟩
        free_chains := halloc'.free_chains
        free_heads := halloc'.free_heads
        head_writable := halloc'.head_writable
        context_lower := h.idle.context_lower
        context_fit := h.idle.context_fit
        context_before := h.idle.context_before
      }
      bump_aligned := halloc'.bump_aligned
      bump_word := halloc'.bump_word
      limit_word := halloc'.limit_word
      bump_writable := halloc'.bump_writable
      arena_access := halloc'.arena_access
    }⟩
  · -- Case 2: bump advance (`lists cls' = []`, `b = bump`, `bump' = bump + classBytes cls'`)
    have hbb := halloc'.base_le_bump
    have hbl := halloc'.bump_le_limit
    have hlf := halloc'.limit_fit
    have hbn' : (b + UInt64.ofNat (classBytes cls')).toNat = b.toNat + classBytes cls' := by
      have hcwm := classWords_le_max hclsMax
      rw [IxCC.Rt.Rc.maxCellWords_eq] at hcwm
      have : classBytes cls' = 8 * classWords cls' := rfl
      exact addr_toNat (by omega)
    let newSlot : Slot := { address := b, cls := cls', kind := .live heap.size }
    let slots' := slots ++ [newSlot]
    have hnz : b ≠ 0 := hcell'.nonzero
    refine ⟨slots', {
      idle := {
        balance := by simpa [unifiedCursorTokens] using hbal'
        fields_live := hfields_live'
        bounds := ⟨hbb, hbl, hlf⟩
        slot_valid := fun s hs => by
          simp only [slots', List.mem_append, List.mem_singleton] at hs
          rcases hs with hso | rfl
          · have hv := h.idle.slot_valid s hso
            exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, by rw [hbn']; omega⟩
          · exact ⟨hcls1, hclsMax, h.bump_aligned, hnz, hb.1, by rw [hbn']; exact Nat.le_refl _⟩
        slot_disjoint := fun i j si sj hi hj hij => by
          by_cases hi' : i < slots.length
          · rw [List.getElem?_append_left hi'] at hi
            by_cases hj' : j < slots.length
            · rw [List.getElem?_append_left hj'] at hj
              exact h.idle.slot_disjoint i j si sj hi hj hij
            · have hje : j = slots.length := by
                have hlt := (List.getElem?_eq_some_iff.mp hj).1
                simp [slots'] at hlt; omega
              subst hje; simp [slots'] at hj; subst hj
              exact Or.inl (h.idle.slot_valid si (List.mem_of_getElem? hi)).2.2.2.2.2
          · have hie : i = slots.length := by
              have hlt := (List.getElem?_eq_some_iff.mp hi).1
              simp [slots'] at hlt; omega
            subst hie; simp [slots'] at hi; subst hi
            have hj' : j < slots.length := by
              have hlt := (List.getElem?_eq_some_iff.mp hj).1
              simp [slots'] at hlt; omega
            rw [List.getElem?_append_left hj'] at hj
            exact Or.inr (h.idle.slot_valid sj (List.mem_of_getElem? hj)).2.2.2.2.2
        slot_accounted := fun n hn1 hn2 => by
          rw [hbn'] at hn2
          by_cases hlt : n < b.toNat
          · obtain ⟨s, hso, h1, h2⟩ := h.idle.slot_accounted n hn1 hlt
            exact ⟨s, List.mem_append_left _ hso, h1, h2⟩
          · exact ⟨newSlot, List.mem_append_right _ List.mem_cons_self,
              by simp only [newSlot]; omega, by simp only [newSlot]; omega⟩
        slot_live := fun s hs loc hlk => by
          simp only [slots', List.mem_append, List.mem_singleton] at hs
          rcases hs with hso | rfl
          · exact hlive_frame s loc hso hlk (Or.inl (h.idle.slot_valid s hso).2.2.2.2.2)
          · simp only [newSlot, SlotKind.live.injEq] at hlk; subst hlk
            exact ⟨1, body, by simpa [heap', Own.AllocPol.mode] using Own.Proof.alloc_cell .rc heap body,
              by simp [addrs', placeAddr, newSlot], hcell'⟩
        placed := fun loc r m bd hcl' => by
          have hlt : loc < heap'.size := Own.Proof.cell?_some hcl'
          have hsz : heap'.size = heap.size + 1 := Own.Proof.alloc_size .rc heap body
          by_cases hold : loc < heap.size
          · rw [(Own.Proof.Ext.alloc .rc heap body).2 loc hold] at hcl'
            obtain ⟨rfl, s, hso, hlk⟩ := h.idle.placed loc r m bd hcl'
            exact ⟨rfl, s, List.mem_append_left _ hso, hlk⟩
          · have hlocEq : loc = heap.size := by omega
            subst hlocEq
            rw [Own.Proof.alloc_cell .rc heap body] at hcl'
            simp only [Own.AllocPol.mode, Option.some.injEq, Cell.live.injEq] at hcl'
            exact ⟨hcl'.2.1.symm, newSlot, List.mem_append_right _ List.mem_cons_self, rfl⟩
        slot_pending := fun s hs loc suf pred hpk => by
          simp only [slots', List.mem_append, List.mem_singleton] at hs
          rcases hs with hso | rfl
          · have hd := h.idle.slot_pending s hso loc suf pred hpk
            have hlt : loc < heap.size := Own.Proof.cell?_some hd
            rw [(Own.Proof.Ext.alloc .rc heap body).2 loc hlt]; exact hd
          · cases hpk
        cursors := trivial
        cursor_distinct := List.nodup_nil
        cursors_placed := fun _ _ _ heq => by simp at heq
        pending_exact := fun s hs loc suf pred => by
          constructor
          · intro hpk
            simp only [slots', List.mem_append, List.mem_singleton] at hs
            rcases hs with hso | rfl
            · exact (h.idle.pending_exact s hso loc suf pred).mp hpk
            · cases hpk
          · rintro ⟨_, _, _, heq, _⟩; simp at heq
        free_exact := fun s hs => by
          simp only [slots', List.mem_append, List.mem_singleton] at hs
          rcases hs with hso | rfl
          · exact h.idle.free_exact s hso
          · simp [newSlot, hempty]
        free_distinct := halloc'.free_distinct
        free_placed := fun c a ha => by
          obtain ⟨s, hso, rfl, rfl, hfk⟩ := h.idle.free_placed c a ha
          exact ⟨s, List.mem_append_left _ hso, rfl, rfl, hfk⟩
        free_chains := halloc'.free_chains
        free_heads := halloc'.free_heads
        head_writable := halloc'.head_writable
        context_lower := h.idle.context_lower
        context_fit := h.idle.context_fit
        context_before := h.idle.context_before
      }
      bump_aligned := halloc'.bump_aligned
      bump_word := halloc'.bump_word
      limit_word := halloc'.limit_word
      bump_writable := halloc'.bump_writable
      arena_access := halloc'.arena_access
    }⟩

/-- Specialized version of `install_fresh_cell` for a non-empty array cell of any supported
element kind (`ElemKind.boxed`, `.packed .w8`, or `.packed .w32`). -/
theorem UnifiedAllocatorReady.install_fresh_arr
    {heap : Heap} {addresses : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {context base bump bump' limit : Word}
    {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    (hHok : HeapOk heap)
    {vs : List RVal} {ws : List Word} {b : Word} {cls' cap' : Nat}
    {k : ElemKind} (hk : SupportedKind k)
    (hne : 0 < vs.length)
    (hstep : AllocStep bump lists cls' b bump' lists')
    (halloc' : ArrayAllocator mem' context base bump' limit lists')
    (hac : ArrCell mem' b 1 cls' cap' k ws)
    (hrel : ListRel (arrElemRel addresses k) vs ws)
    (hvb : ∀ v ∈ vs, Own.Plain.Bounded heap.size v)
    (hfr : MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls' y))
    (hfieldsLive : ∀ child, .loc child ∈ vs →
      ∃ cr cb, heap.cell? child = some (.live cr .dyn cb))
    (hbal' : Balance (heap.alloc .rc (Own.Plain.arrBody vs)).2 external' []) :
    ∃ slots',
      UnifiedAllocatorReady (heap.alloc .rc (Own.Plain.arrBody vs)).2
        (placeAddr addresses heap.size b) mem' external' context base bump' limit slots' lists' := by
  have hlo := hac.shell.cls_lo
  unfold minArrayClass at hlo
  have hcell' : UnifiedLiveCell (placeAddr addresses heap.size b) mem' b 1 cls' (Own.Plain.arrBody vs) :=
    .arr rfl hne k hk cap' ws hac (listRel_arrElemRel_placeAddr hrel hvb)
  exact h.install_fresh_cell hHok hstep (by omega) hac.shell.cls_hi halloc' hcell' hfr
    hfieldsLive hbal'

/-- Variant of `install_fresh_arr` for shared copying `set`/`push`/`pop` (including kind
promotion), where an existing shared array `la` (`refs > 1`) also decrements its count word
(`refs ↦ refs - 1`) in the same operation. -/
theorem UnifiedAllocatorReady.install_fresh_arr_dec
    {heap : Heap} {addresses : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {context base bump bump' limit : Word}
    {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    (hHok : HeapOk heap)
    {la refsA clsA capA : Nat} {kA : ElemKind} (hkA : SupportedKind kA)
    {bodyA : Body} {a : Word} {xsA : List Word}
    (hca : heap.cell? la = some (.live refsA .dyn bodyA)) (hsh : 1 < refsA)
    (haa : addresses la = some a)
    (haca' : ArrCell mem' a (refsA - 1) clsA capA kA xsA)
    (hbodyA_arr : bodyA.ctor = Fir.arrInfo bodyA.fields.length ∧ 0 < bodyA.fields.length ∧
      ListRel (arrElemRel addresses kA) bodyA.fields xsA)
    {vs : List RVal} {ws : List Word} {b : Word} {cls' cap' : Nat}
    {k : ElemKind} (hk : SupportedKind k)
    (hne : 0 < vs.length)
    (hstep : AllocStep bump lists cls' b bump' lists')
    (halloc' : ArrayAllocator mem' context base bump' limit lists')
    (hac : ArrCell mem' b 1 cls' cap' k ws)
    (hrel : ListRel (arrElemRel addresses k) vs ws)
    (hvb : ∀ v ∈ vs, Own.Plain.Bounded heap.size v)
    (hfr : MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls' y ∨ CountWord a y))
    (hfieldsLive : ∀ child, .loc child ∈ vs →
      ∃ cr cb, heap.cell? child = some (.live cr .dyn cb))
    (hbal' : Balance (setCell (heap.alloc .rc (Own.Plain.arrBody vs)).2 la
        (.live (refsA - 1) .dyn bodyA)) external' []) :
    ∃ slots',
      UnifiedAllocatorReady
        (setCell (heap.alloc .rc (Own.Plain.arrBody vs)).2 la (.live (refsA - 1) .dyn bodyA))
        (placeAddr addresses heap.size b) mem' external' context base bump' limit slots' lists' := by
  -- First decrement `la` in the abstract heap and keep a clean MemFrame on `mem` except `CountWord a`.
  obtain ⟨_, slotA, hsmA, hskA, haA, hcellA⟩ := h.idle.live_slot hca
  have haEq : a = slotA.address := Option.some.inj (haa.symm.trans haA)
  subst haEq
  have hdisjAB : slotA.address.toNat + classBytes slotA.cls ≤ b.toNat ∨
      b.toNat + classBytes cls' ≤ slotA.address.toNat := by
    rcases hstep with ⟨hhead, _, _⟩ | ⟨_, _, rfl, _⟩
    · obtain ⟨sf, hsf, rfl, rfl, hfk⟩ := h.idle.free_placed cls' b (by rw [hhead]; exact List.mem_cons_self)
      have hne' : slotA.address ≠ sf.address := fun e => by
        have := h.idle.slot_unique_by_address hsmA hsf e; subst this; rw [hskA] at hfk; cases hfk
      exact h.idle.slot_disjoint_of_ne hsmA hsf hne'
    · exact Or.inl (h.idle.slot_valid slotA hsmA).2.2.2.2.2
  have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
  have hbyteEq : ∀ off < 4, mem'.bytes (slotA.address + UInt64.ofNat off) =
      mem.bytes (slotA.address + UInt64.ofNat off) := by
    intro off hoff
    have hfitA := hcellA.fit
    have h16A := hcellA.classBytes_ge_16
    apply hfr.bytes
    intro ht
    have haOff : (slotA.address + UInt64.ofNat off).toNat = slotA.address.toNat + off :=
      addr_toNat (by omega)
    rcases ht with hal | hcb | hcw
    · exact hallocA.not_allocBytes h.toArrayAllocator _ (by rw [haOff]; omega) (by rw [haOff]; omega) hal
    · unfold CellBytes at hcb; rw [haOff] at hcb; rcases hdisjAB with hd | hd <;> omega
    · unfold CountWord at hcw; rw [haOff] at hcw; omega
  have hclsA_kA : slotA.cls = clsA ∧
      ∀ k0 cap0 xs0, ArrCell mem slotA.address refsA slotA.cls cap0 k0 xs0 → SupportedKind k0 → k0 = kA := by
    cases hcellA with
    | ctor hne' _ _ => rw [hbodyA_arr.1] at hne'; exact absurd rfl hne'
    | arr _ _ k0 hk0 _ _ hac0 _ =>
      have h1 := hac0.shell.class_load
      have h2 := haca'.shell.class_load
      have hfit0 := hac0.shell.fit
      have h240 := hac0.shell.classBytes_ge_24
      have hhi0 := hac0.shell.cls_hi
      have hhi1 := haca'.shell.cls_hi
      have hloadEq : loadWord mem' .w8 .zero (slotA.address + 1) =
          loadWord mem .w8 .zero (slotA.address + 1) := by
        unfold loadWord
        rw [read?_ok (fun j hj => by
            have : j = 0 := by simp [Width.bytes] at hj; omega
            subst this; rw [hfr.readable]; simpa using (hac0.shell.access 1 (by omega)).1),
          read?_ok (fun j hj => by
            have : j = 0 := by simp [Width.bytes] at hj; omega
            subst this; simpa using (hac0.shell.access 1 (by omega)).1)]
        congr 1; simp only [Memory.read, X86.Memory.readLittle, Width.bytes]
        have h0 : slotA.address + 1 + UInt64.ofNat 0 = slotA.address + UInt64.ofNat 1 := UInt64.add_zero _
        rw [h0, hbyteEq 1 (by omega)]
      rw [h1, h2] at hloadEq
      have hinj := congrArg UInt64.toNat (Option.some.inj hloadEq)
      rw [u64_toNat_ofNat_lt (by unfold maxClass at hhi1; omega),
        u64_toNat_ofNat_lt (by unfold maxClass at hhi0; omega)] at hinj
      refine ⟨hinj.symm, fun k0 cap0 xs0 hac0' hk0' => ?_⟩
      have ht1 := arrShell_tag_load hac0'.shell
      have ht2 := arrShell_tag_load haca'.shell
      have htagEq : loadWord mem' .w16 .zero (slotA.address + 2) =
          loadWord mem .w16 .zero (slotA.address + 2) := by
        unfold loadWord
        rw [read?_ok (fun j hj => by
            have hj2 : j < 2 := by simp [Width.bytes] at hj; omega
            rw [hfr.readable]
            have ha2 : slotA.address + 2 + UInt64.ofNat j = slotA.address + UInt64.ofNat (2 + j) := by
              apply UInt64.toNat_inj.mp
              have h2a : (slotA.address + 2).toNat = slotA.address.toNat + 2 := by
                simpa using addr_toNat (a := slotA.address) (i := 2) (by omega)
              rw [addr_toNat (by rw [h2a]; omega), h2a, addr_toNat (by omega)]; omega
            rw [ha2]; exact (hac0.shell.access (2 + j) (by omega)).1),
          read?_ok (fun j hj => by
            have hj2 : j < 2 := by simp [Width.bytes] at hj; omega
            have ha2 : slotA.address + 2 + UInt64.ofNat j = slotA.address + UInt64.ofNat (2 + j) := by
              apply UInt64.toNat_inj.mp
              have h2a : (slotA.address + 2).toNat = slotA.address.toNat + 2 := by
                simpa using addr_toNat (a := slotA.address) (i := 2) (by omega)
              rw [addr_toNat (by rw [h2a]; omega), h2a, addr_toNat (by omega)]; omega
            rw [ha2]; exact (hac0.shell.access (2 + j) (by omega)).1)]
        congr 1; simp only [Memory.read, X86.Memory.readLittle, Width.bytes]
        have h20 : slotA.address + 2 + UInt64.ofNat 0 = slotA.address + UInt64.ofNat 2 := by
          simpa using UInt64.add_zero (slotA.address + 2)
        have h21 : slotA.address + 2 + UInt64.ofNat 1 = slotA.address + UInt64.ofNat 3 := by
          apply UInt64.toNat_inj.mp
          have h2a : (slotA.address + 2).toNat = slotA.address.toNat + 2 := by
            simpa using addr_toNat (a := slotA.address) (i := 2) (by omega)
          rw [addr_toNat (by rw [h2a]; omega), h2a, addr_toNat (by omega)]
        rw [h20, h21, hbyteEq 2 (by omega), hbyteEq 3 (by omega)]
      rw [ht1, ht2] at htagEq
      have htinj := congrArg UInt64.toNat (Option.some.inj htagEq)
      have hlt0 : k0.tag < 2 ^ 64 := by rcases hk0' with rfl | rfl | rfl <;> decide
      have hltA : kA.tag < 2 ^ 64 := by rcases hkA with rfl | rfl | rfl <;> decide
      rw [u64_toNat_ofNat_lt hltA, u64_toNat_ofNat_lt hlt0] at htinj
      exact SupportedKind.eq_of_tag hk0' hkA htinj.symm
  have hclsA : slotA.cls = clsA := hclsA_kA.1
  have hkA_eq := hclsA_kA.2
  subst hclsA
  have hfitA := hcellA.fit
  have h16A := hcellA.classBytes_ge_16
  let mem0 := storeCount mem slotA.address (UInt64.ofNat (refsA - 2))
  let heap0 := setCell heap la (.live (refsA - 1) .dyn bodyA)
  have hlaLt : la < heap.size := Own.Proof.cell?_some hca
  have hfr0 := storeCount_frame mem slotA.address (UInt64.ofNat (refsA - 2)) (by omega)
  have hmf0 : MemFrame mem mem0 (Span (slotA.address.toNat + 4) 4) :=
    ⟨hfr0.readable, hfr0.writable, fun x hx => hfr0.outside x (by unfold Span at hx; omega)⟩
  have hprot0 : ProtectedFrame mem mem0 context base bump := by
    have hv := h.idle.slot_valid slotA hsmA
    have hb := h.idle.bounds
    have hcf := h.idle.context_fit; have hcb := h.idle.context_before; have hcl := h.idle.context_lower
    refine ⟨hfr0.readable, hfr0.writable, fun x hx _ => hfr0.outside x ?_⟩
    rcases hx with hx | hx <;> omega
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slotA.address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ Span (slotA.address.toNat + 4) 4 k := by
    intro s hs hne' k hk1 hk2 hsp
    unfold Span at hsp; rcases h.idle.slot_disjoint_of_ne hs hsmA hne' with hd | hd <;> omega
  have hmf0' : MemFrame mem0 mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls' y) := by
    refine ⟨by rw [hfr.readable, hfr0.readable],
      by rw [hfr.writable, hfr0.writable], ?_⟩
    intro x hout
    by_cases hcw : CountWord slotA.address x.toNat
    · -- Both `mem0` and `mem'` carry the exact same 8-byte header word `kA.header slotA.cls (refsA - 1)`!
      unfold CountWord at hcw
      have hhdr0 : WordAt mem0 slotA.address (kA.header slotA.cls (refsA - 1)) := by
        have hbdA := hcellA.bounded
        cases hcellA with
        | ctor hne' _ _ => rw [hbodyA_arr.1] at hne'; exact absurd rfl hne'
        | arr _ _ k0 hk0 cap0 xs0 hac0 _ =>
          have hk0eq : k0 = kA := hkA_eq k0 cap0 xs0 hac0 hk0
          subst hk0eq
          have hsc := hac0.shell.withCount (refs' := refsA - 1) (by omega) (by omega)
          simpa [mem0, show refsA - 1 - 1 = refsA - 2 by omega] using hsc.header_word
      have hhdr' : WordAt mem' slotA.address (kA.header slotA.cls (refsA - 1)) :=
        haca'.shell.header_word
      have hoff : x.toNat - slotA.address.toNat < 8 := by omega
      have hxEq : x = slotA.address + UInt64.ofNat (x.toNat - slotA.address.toNat) := by
        apply UInt64.toNat_inj.mp
        rw [addr_toNat (by omega)]; omega
      rw [hxEq, hhdr'.bytes _ hoff, hhdr0.bytes _ hoff]
    · rw [hfr0.outside x (by unfold CountWord at hcw; omega)]
      exact hfr.bytes x (fun ht => by
        rcases ht with h1 | h2 | h3
        · exact hout (Or.inl h1)
        · exact hout (Or.inr h2)
        · exact hcw h3)
  have hheapEq : (heap0.alloc .rc (Own.Plain.arrBody vs)).2 =
      setCell (heap.alloc .rc (Own.Plain.arrBody vs)).2 la (.live (refsA - 1) .dyn bodyA) := by
    cases heap with
    | mk cells =>
      simp only [heap0, setCell, Own.Heap.alloc, Own.Heap.mk.injEq, Array.set!_eq_setIfInBounds]
      have hlaSz : la < cells.size := hlaLt
      apply Array.ext
      · simp
      · intro i hi1 hi2
        simp only [Array.setIfInBounds, hlaSz, Array.size_push, show la < cells.size + 1 by omega,
          ↓reduceDIte, Array.getElem_push, Array.getElem_set]
        by_cases hilt : i < cells.size
        · simp only [Array.size_set, hilt, ↓reduceDIte, Array.getElem_set]
        · have hie : i = cells.size := by simp at hi1; omega
          subst hie
          simp [Array.size_set, show la ≠ cells.size by omega]
  have hH0sz : heap0.size = heap.size := by
    simp [heap0, setCell, Own.Heap.size, Array.set!_eq_setIfInBounds]
  have hH0ok : HeapOk heap0 := by
    intro loc r m bd hcl
    rw [Own.Rc.setCell_cell heap la _ hlaLt loc] at hcl
    by_cases hloc : la = loc
    · subst hloc; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl
      rcases hcl with ⟨_, rfl, rfl⟩; exact ⟨rfl, by omega, (hHok la refsA .dyn bodyA hca).2.2⟩
    · simp only [hloc, ↓reduceIte] at hcl; exact hHok loc r m bd hcl
  have hextLa : 1 ≤ external la := by
    have hb0 := h.idle.balance la
    have hb1 := hbal' la
    simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
      List.flatten_nil, refsIn, Nat.add_zero] at hb0 hb1
    have hd0 : dynCount heap la = refsA := by simp [dynCount, hca]
    have hcaAlloc : (heap.alloc .rc (Own.Plain.arrBody vs)).2.cell? la = some (.live refsA .dyn bodyA) := by
      rw [(Own.Proof.Ext.alloc .rc heap _).2 la hlaLt]; exact hca
    have hla' : la < (heap.alloc .rc (Own.Plain.arrBody vs)).2.size := by
      rw [Own.Proof.alloc_size]; omega
    have hd1 : dynCount (setCell (heap.alloc .rc (Own.Plain.arrBody vs)).2 la (.live (refsA - 1) .dyn bodyA)) la =
        refsA - 1 := by
      simp [dynCount, Own.Rc.setCell_cell _ la _ hla' la]
    have hedge : edgeCount (setCell (heap.alloc .rc (Own.Plain.arrBody vs)).2 la (.live (refsA - 1) .dyn bodyA)) la =
        edgeCount heap la + refsIn la vs := by
      rw [Own.Rc.edgeCount_set_count hcaAlloc la, Own.Rc.edgeCount_alloc]; rfl
    rw [hd0] at hb0; rw [hd1, hedge] at hb1; omega
  have h0 : UnifiedAllocatorReady heap0 addresses mem0
      (fun k => if k = la then external k - 1 else external k) context base bump limit slots lists := by
    have hidle0 : UnifiedReleaseInvariant heap0 addresses mem0
        (fun k => if k = la then external k - 1 else external k) none [] context base bump limit slots lists := {
      balance := fun k => by
        have hbk := h.idle.balance k
        have hedge : edgeCount heap0 k = edgeCount heap k := Own.Rc.edgeCount_set_count hca k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hbk ⊢
        rw [hedge]
        by_cases hkl : k = la
        · subst hkl
          have hdk : dynCount heap0 k = refsA - 1 := by
            simp [heap0, dynCount, Own.Rc.setCell_cell heap k _ hlaLt k]
          have hdk0 : dynCount heap k = refsA := by simp [dynCount, hca]
          rw [hdk]; rw [hdk0] at hbk; simp; omega
        · have hne' : ¬ la = k := Ne.symm hkl
          have hdk : dynCount heap0 k = dynCount heap k := by
            simp [heap0, dynCount, Own.Rc.setCell_cell heap la _ hlaLt k, hne']
          rw [hdk]; simp [hkl]; omega
      fields_live := fun loc r b' child hcl hmem => by
        rw [Own.Rc.setCell_cell heap la _ hlaLt loc] at hcl
        by_cases hloc : la = loc
        · subst hloc; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl
          rcases hcl with ⟨_, _, rfl⟩
          obtain ⟨cr, cb, hch⟩ := h.idle.fields_live la refsA bodyA child hca hmem
          by_cases hcl' : la = child
          · subst hcl'; exact ⟨refsA - 1, bodyA, by simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt la]⟩
          · exact ⟨cr, cb, by simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt child, hcl', hch]⟩
        · simp only [hloc, ↓reduceIte] at hcl
          obtain ⟨cr, cb, hch⟩ := h.idle.fields_live loc r b' child hcl hmem
          by_cases hcl' : la = child
          · subst hcl'; exact ⟨refsA - 1, bodyA, by simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt la]⟩
          · exact ⟨cr, cb, by simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt child, hcl', hch]⟩
      bounds := h.idle.bounds
      slot_valid := h.idle.slot_valid
      slot_disjoint := h.idle.slot_disjoint
      slot_accounted := h.idle.slot_accounted
      slot_live := fun s hs loc hlk => by
        obtain ⟨r, b', hcl, hal, hlc⟩ := h.idle.slot_live s hs loc hlk
        by_cases hloc : la = loc
        · subst hloc
          have hsEq : s = slotA := h.idle.slot_unique_by_address hs hsmA (Option.some.inj (hal.symm.trans haA))
          subst hsEq; rw [hca] at hcl; cases hcl
          have hwc := hlc.withCount (refs' := refsA - 1) (by omega) (by have := hlc.bounded; omega)
          rw [show refsA - 1 - 1 = refsA - 2 by omega] at hwc
          exact ⟨refsA - 1, bodyA, by simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt la], haA, hwc⟩
        · have hne' : s.address ≠ slotA.address := fun heq => by
            have hsEq := h.idle.slot_unique_by_address hs hsmA heq
            subst hsEq; rw [hlk] at hskA; cases hskA; exact hloc rfl
          exact ⟨r, b', by simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt loc, hloc, hcl], hal,
            hlc.frame hmf0 (hdisj_other s hs hne')⟩
      placed := fun loc r m b' hcl => by
        rw [Own.Rc.setCell_cell heap la _ hlaLt loc] at hcl
        by_cases hloc : la = loc
        · subst hloc; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl
          exact ⟨hcl.2.1.symm, slotA, hsmA, hskA⟩
        · simp only [hloc, ↓reduceIte] at hcl; exact h.idle.placed loc r m b' hcl
      slot_pending := fun s hs loc suf pred hpk => by
        have hd := h.idle.slot_pending s hs loc suf pred hpk
        have hne' : la ≠ loc := fun e => by subst e; rw [hca] at hd; cases hd
        simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt loc, hne', hd]
      cursors := trivial
      cursor_distinct := List.nodup_nil
      cursors_placed := fun _ _ _ heq => by simp at heq
      pending_exact := h.idle.pending_exact
      free_exact := h.idle.free_exact
      free_distinct := h.idle.free_distinct
      free_placed := h.idle.free_placed
      free_chains := h.idle.freeChains_frame hmf0 (fun s hs hfk k hk1 hk2 hsp => by
        have hne' : s.address ≠ slotA.address := fun e => by
          have := h.idle.slot_unique_by_address hs hsmA e
          subst this; rw [hfk] at hskA; cases hskA
        exact hdisj_other s hs hne' k hk1 (by have := h.idle.slot_bytes_pos hs; omega) hsp)
      free_heads := h.idle.freeHeads_frame hmf0 (fun k hk1 hk2 hsp => by
        unfold Span at hsp; have hv := h.idle.slot_valid slotA hsmA
        have hcb := h.idle.context_before; omega)
      head_writable := fun c hc1 hc2 j hj => by
        rw [hfr0.writable]; exact h.idle.head_writable c hc1 hc2 j hj
      context_lower := h.idle.context_lower
      context_fit := h.idle.context_fit
      context_before := h.idle.context_before
    }
    exact h.after_protected hprot0 hidle0
  have hfl0 : ∀ child, .loc child ∈ vs → ∃ cr cb, heap0.cell? child = some (.live cr .dyn cb) := by
    intro child hm
    obtain ⟨cr, cb, hch⟩ := hfieldsLive child hm
    by_cases hcl' : la = child
    · subst hcl'; exact ⟨refsA - 1, bodyA, by simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt la]⟩
    · exact ⟨cr, cb, by simp [heap0, Own.Rc.setCell_cell heap la _ hlaLt child, hcl', hch]⟩
  obtain ⟨slots', hready'⟩ := h0.install_fresh_arr hH0ok hk hne hstep halloc' hac hrel
    (by rwa [hH0sz]) hmf0' hfl0 (by rw [hheapEq]; exact hbal')
  rw [hheapEq, hH0sz] at hready'
  exact ⟨slots', hready'⟩

/-- In-place replacement of a unique array cell `l` (`reuseCell H l (arrBody vs')`) at the exact
same physical slot `slot.address` (for unique `set`, unique `push` with room, and unique `pop`). -/
theorem UnifiedAllocatorReady.replace_unique_arr
    {heap heap₁ : Heap} {addresses : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    (hHok : HeapOk heap)
    {l : Nat} {body : Body} (hc : heap.cell? l = some (.live 1 .dyn body))
    {vs' : List RVal} {ws' : List Word} {cap : Nat}
    {k : ElemKind} (hk : SupportedKind k)
    (hne : 0 < vs'.length)
    (hreuse : reuseCell heap l (Own.Plain.arrBody vs') = some (.loc heap.size, heap₁))
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot)
    (hsk : slot.kind = .live l) (ha : addresses l = some slot.address)
    (hac' : ArrCell mem' slot.address 1 slot.cls cap k ws')
    (hrel' : ListRel (arrElemRel addresses k) vs' ws')
    (hvb' : ∀ v ∈ vs', Own.Plain.Bounded heap.size v)
    (hnoSelf : ∀ v ∈ vs', v ≠ .loc l)
    (hfr : MemFrame mem mem' (CellBytes slot.address slot.cls))
    (hfieldsLive : ∀ child, .loc child ∈ vs' →
      ∃ cr cb, heap₁.cell? child = some (.live cr .dyn cb))
    (hbal' : Balance heap₁ external' []) :
    let slots' := setSlot slots idx slot (.live heap.size)
    UnifiedAllocatorReady heap₁ (placeAddr addresses heap.size slot.address)
      mem' external' context base bump limit slots' lists ∧
    ProtectedFrame mem mem' context base bump := by
  intro slots'
  have hsm : slot ∈ slots := List.mem_of_getElem? hidx
  have hv := h.idle.slot_valid slot hsm
  have hb := h.idle.bounds
  have hcf := h.idle.context_fit; have hcb := h.idle.context_before; have hcl := h.idle.context_lower
  have hlLt : l < heap.size := Own.Proof.cell?_some hc
  obtain ⟨_, hH₁eq⟩ := Own.Rc.reuseCell_of_some hc hreuse
  subst hH₁eq
  have hcellAt : ∀ k, (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')).cell? k =
      if k = heap.size then some (.live 1 .dyn (Own.Plain.arrBody vs'))
      else if k = l then some .dead
      else heap.cell? k := by
    intro k
    rw [Own.Rc.reusedHeap_cell hlLt]
    by_cases hk1 : k = heap.size
    · simp [hk1]
    · by_cases hk2 : k = l
      · simp [hk1, hk2]
      · simp [hk1, hk2, Ne.symm hk2]
  have hprot : ProtectedFrame mem mem' context base bump := by
    refine ⟨hfr.readable, hfr.writable, fun a ha' _ => hfr.bytes a ?_⟩
    unfold CellBytes; rcases ha' with ha' | ha' <;> omega
  let addrs' := placeAddr addresses heap.size slot.address
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slot.address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ CellBytes slot.address slot.cls k := by
    intro s hs hne' k hk1 hk2 hcb'
    unfold CellBytes at hcb'; rcases h.idle.slot_disjoint_of_ne hs hsm hne' with hd | hd <;> omega
  have hlive_ne_l : ∀ loc r bd, heap.cell? loc = some (.live r .dyn bd) → loc ≠ l →
      ∀ child, .loc child ∈ bd.fields → child ≠ l := by
    intro loc r bd hcl' hne child hmem heq
    rw [heq] at hmem
    have hbl' := hbal' l
    have hd' : dynCount (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')) l = 0 := by
      rw [dynCount, hcellAt l, ite_eq_right (Nat.ne_of_lt hlLt), ite_eq_left rfl]
    have hcl'' : (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')).cell? loc = some (.live r .dyn bd) := by
      have hlocLt : loc < heap.size := Own.Proof.cell?_some hcl'
      rw [hcellAt loc, ite_eq_right (Nat.ne_of_lt hlocLt), ite_eq_right hne]; exact hcl'
    have hed' : 0 < edgeCount (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')) l := by
      have h1 := Own.Rc.refsIn_fields_le hcl'' l
      have h2 := Own.Rc.refsIn_pos hmem
      omega
    rw [hd'] at hbl'; omega
  have hidle' : UnifiedReleaseInvariant (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs'))
      addrs' mem' external' none [] context base bump limit slots' lists := {
    balance := by simpa [unifiedCursorTokens] using hbal'
    fields_live := fun loc r bd child hcl' hmem => by
      rw [hcellAt loc] at hcl'
      by_cases h1 : loc = heap.size
      · subst h1; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl'
        rcases hcl' with ⟨_, _, rfl⟩
        exact hfieldsLive child hmem
      · simp only [h1, ↓reduceIte] at hcl'
        by_cases h2 : loc = l
        · simp [h2] at hcl'
        · simp only [h2, ↓reduceIte] at hcl'
          obtain ⟨cr, cb, hch⟩ := h.idle.fields_live loc r bd child hcl' hmem
          have hchNe : child ≠ l := hlive_ne_l loc r bd hcl' h2 child hmem
          have hchLt : child < heap.size := Own.Proof.cell?_some hch
          exact ⟨cr, cb, by rw [hcellAt child, ite_eq_right (Nat.ne_of_lt hchLt), ite_eq_right hchNe]; exact hch⟩
    bounds := h.idle.bounds
    slot_valid := fun s hs => by
      rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
      · exact h.idle.slot_valid slot hsm
      · exact h.idle.slot_valid s hso
    slot_disjoint := fun i j si sj hi hj hij => by
      have hlen : slots'.length = slots.length := by simp [slots', setSlot]
      have hilt : i < slots.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
      have hjlt : j < slots.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
      have hget : ∀ (k : Nat) (sk : Slot) (hk : k < slots.length),
          slots'[k]? = some sk → sk.address = slots[k].address ∧ sk.cls = slots[k].cls := by
        intro k sk hk hsk'
        have he := Option.some.inj ((List.getElem?_eq_getElem (by rw [hlen]; exact hk)).symm.trans hsk')
        rw [← he]; by_cases h1 : k = idx
        · subst h1
          have hEq : slots[k] = slot := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hidx)
          simp [slots', setSlot, hEq]
        · simp [slots', setSlot, List.getElem_set_ne (Ne.symm h1)]
      have hsi := hget i si hilt hi
      have hsj := hget j sj hjlt hj
      rw [hsi.1, hsi.2, hsj.1, hsj.2]
      exact h.idle.slot_disjoint i j slots[i] slots[j]
        (List.getElem?_eq_getElem hilt) (List.getElem?_eq_getElem hjlt) hij
    slot_accounted := fun n hn1 hn2 => by
      obtain ⟨s, hso, h1, h2⟩ := h.idle.slot_accounted n hn1 hn2
      by_cases heq : s = slot
      · rw [heq] at h1 h2; exact ⟨{ slot with kind := .live heap.size }, setSlot_mem_self hidx, h1, h2⟩
      · exact ⟨s, setSlot_mem_other hidx hso heq, h1, h2⟩
    slot_live := fun s hs loc hlk => by
      rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, hne⟩
      · simp only [SlotKind.live.injEq] at hlk; subst hlk
        exact ⟨1, Own.Plain.arrBody vs', by rw [hcellAt heap.size]; simp,
          by simp [addrs', placeAddr],
          .arr rfl hne k hk cap ws' hac' (listRel_arrElemRel_placeAddr hrel' hvb')⟩
      · obtain ⟨r, bd, hcl0, hal0, hlc0⟩ := h.idle.slot_live s hso loc hlk
        have hlocNe : loc ≠ l := fun e => by
          subst e; obtain ⟨_, slot2, hsm2, hsk2, ha2, _⟩ := h.idle.live_slot hc
          have := Option.some.inj (hal0.symm.trans ha)
          exact hne this
        have hlocLt : loc < heap.size := Own.Proof.cell?_some hcl0
        have hbdOk := hHok loc r .dyn bd hcl0
        have hcongr : ∀ v ∈ bd.fields, valueWord addrs' v = valueWord addresses v := by
          intro v hv
          apply placeAddr_old
          cases v with
          | loc k => have hk : k < loc := hbdOk.2.2.2.2 k hv; show k < heap.size; omega
          | lit _ | ctor0 _ | erased => trivial
        refine ⟨r, bd, by rw [hcellAt loc, if_neg (Nat.ne_of_lt hlocLt), if_neg hlocNe]; exact hcl0,
          by simp [addrs', placeAddr, Nat.ne_of_lt hlocLt, hal0],
          (hlc0.map_congr hcongr).frame hfr (hdisj_other s hso hne)⟩
    placed := fun loc r m bd hcl' => by
      rw [hcellAt loc] at hcl'
      by_cases h1 : loc = heap.size
      · subst h1; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl'
        exact ⟨hcl'.2.1.symm, { slot with kind := .live heap.size }, setSlot_mem_self hidx, rfl⟩
      · simp only [h1, ↓reduceIte] at hcl'
        by_cases h2 : loc = l
        · simp [h2] at hcl'
        · simp only [h2, ↓reduceIte] at hcl'
          obtain ⟨rfl, s, hso, hlk⟩ := h.idle.placed loc r m bd hcl'
          have hne : s ≠ slot := fun e => by subst e; rw [hsk] at hlk; cases hlk; exact h2 rfl
          exact ⟨rfl, s, setSlot_mem_other hidx hso hne, hlk⟩
    slot_pending := fun s hs loc suf pred hpk => by
      rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
      · cases hpk
      · have hd := h.idle.slot_pending s hso loc suf pred hpk
        have hne' : loc ≠ l := fun e => by subst e; rw [hc] at hd; cases hd
        have hlt : loc < heap.size := Own.Proof.cell?_some hd
        rw [hcellAt loc, if_neg (Nat.ne_of_lt hlt), if_neg hne']; exact hd
    cursors := trivial
    cursor_distinct := List.nodup_nil
    cursors_placed := fun _ _ _ heq => by simp at heq
    pending_exact := fun s hs loc suf pred => by
      constructor
      · intro hpk
        rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
        · cases hpk
        · exact (h.idle.pending_exact s hso loc suf pred).mp hpk
      · rintro ⟨_, _, _, heq, _⟩; simp at heq
    free_exact := fun s hs => by
      rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
      · constructor
        · intro hc'; cases hc'
        · intro hm; have := (h.idle.free_exact slot hsm).mpr hm; rw [hsk] at this; cases this
      · exact h.idle.free_exact s hso
    free_distinct := h.idle.free_distinct
    free_placed := fun c a ha => by
      obtain ⟨s, hso, rfl, rfl, hfk⟩ := h.idle.free_placed c a ha
      have hne : s ≠ slot := fun e => by subst e; rw [hsk] at hfk; cases hfk
      exact ⟨s, setSlot_mem_other hidx hso hne, rfl, rfl, hfk⟩
    free_chains := h.idle.freeChains_frame hfr (fun s hs hfk k hk1 hk2 hcb' => by
      have hne' : s.address ≠ slot.address := fun e => by
        have := h.idle.slot_unique_by_address hs hsm e; subst this; rw [hsk] at hfk; cases hfk
      exact hdisj_other s hs hne' k hk1 (by have := h.idle.slot_bytes_pos hs; omega) hcb')
    free_heads := h.idle.freeHeads_frame hfr (fun k hk1 hk2 hcb' => by
      unfold CellBytes at hcb'; omega)
    head_writable := fun c hc1 hc2 j hj => by
      rw [hfr.writable]; exact h.idle.head_writable c hc1 hc2 j hj
    context_lower := h.idle.context_lower
    context_fit := h.idle.context_fit
    context_before := h.idle.context_before
  }
  exact ⟨{
    idle := hidle'
    bump_aligned := h.bump_aligned
    bump_word := by
      have hba : (bumpAddress context).toNat = context.toNat - 40 := by
        simpa [bumpAddress] using h.toArrayAllocator.bump_toNat
      exact hprot.word h.bump_word
        (fun j hj => Or.inl (by rw [addr_toNat (by omega), hba]; omega))
        (fun j hj => Or.inl (by rw [addr_toNat (by omega), hba]; omega))
    limit_word := by
      have hla : (limitAddress context).toNat = context.toNat - 32 := by
        simpa [limitAddress] using h.toArrayAllocator.limit_toNat
      exact hprot.word h.limit_word
        (fun j hj => Or.inl (by rw [addr_toNat (by omega), hla]; omega))
        (fun j hj => Or.inl (by rw [addr_toNat (by omega), hla]; omega))
    bump_writable := fun i hi => by rw [hprot.writable]; exact h.bump_writable i hi
    arena_access := fun a ha1 ha2 => by
      rw [hprot.readable, hprot.writable]; exact h.arena_access a ha1 ha2
  }, hprot⟩

/-- Unique growing `push` (`push_grow_step`): installs the new larger cell `b` at `heap.size`
via `AllocStep` AND recycles the old unique array slot `slotA` onto `pushFree lists' slotA.cls slotA.address`. -/
theorem UnifiedAllocatorReady.grow_unique_arr
    {heap heap₁ : Heap} {addresses : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {context base bump bump' limit : Word}
    {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    (hHok : HeapOk heap)
    {l : Nat} {body : Body} (hc : heap.cell? l = some (.live 1 .dyn body))
    {slotA : Slot} (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l)
    (haA : addresses l = some slotA.address)
    {vs' : List RVal} {ws' : List Word} {b : Word} {cls' cap' : Nat}
    {k : ElemKind} (hk : SupportedKind k)
    (hne : 0 < vs'.length)
    (hreuse : reuseCell heap l (Own.Plain.arrBody vs') = some (.loc heap.size, heap₁))
    (hstep : AllocStep bump lists cls' b bump' lists')
    (halloc' : ArrayAllocator mem' context base bump' limit (pushFree lists' slotA.cls slotA.address))
    (hac' : ArrCell mem' b 1 cls' cap' k ws')
    (hrel' : ListRel (arrElemRel addresses k) vs' ws')
    (hvb' : ∀ v ∈ vs', Own.Plain.Bounded heap.size v)
    (hfr : MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls' y ∨
      CellBytes slotA.address slotA.cls y ∨ AllocBytes context lists' y))
    (hfieldsLive : ∀ child, .loc child ∈ vs' →
      ∃ cr cb, heap₁.cell? child = some (.live cr .dyn cb))
    (hbal' : Balance heap₁ external' []) :
    ∃ slots',
      UnifiedAllocatorReady heap₁ (placeAddr addresses heap.size b)
        mem' external' context base bump' limit slots' (pushFree lists' slotA.cls slotA.address) := by
  have hlo' := hac'.shell.cls_lo; unfold minArrayClass at hlo'
  have hcls1 : 1 ≤ cls' := by omega
  have hclsMax : cls' ≤ maxClass := hac'.shell.cls_hi
  have hlLt : l < heap.size := Own.Proof.cell?_some hc
  obtain ⟨_, hH₁eq⟩ := Own.Rc.reuseCell_of_some hc hreuse
  subst hH₁eq
  have hcellAt : ∀ k, (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')).cell? k =
      if k = heap.size then some (.live 1 .dyn (Own.Plain.arrBody vs'))
      else if k = l then some .dead
      else heap.cell? k := by
    intro k
    rw [Own.Rc.reusedHeap_cell hlLt]
    by_cases hk1 : k = heap.size
    · simp [hk1]
    · by_cases hk2 : k = l
      · simp [hk1, hk2]
      · simp [hk1, hk2, Ne.symm hk2]
  have hlive_ne_l : ∀ loc r bd, heap.cell? loc = some (.live r .dyn bd) → loc ≠ l →
      ∀ child, .loc child ∈ bd.fields → child ≠ l := by
    intro loc r bd hcl' hne child hmem heq
    rw [heq] at hmem
    have hbl' := hbal' l
    have hd' : dynCount (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')) l = 0 := by
      rw [dynCount, hcellAt l, ite_eq_right (Nat.ne_of_lt hlLt), ite_eq_left rfl]
    have hcl'' : (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')).cell? loc = some (.live r .dyn bd) := by
      have hlocLt : loc < heap.size := Own.Proof.cell?_some hcl'
      rw [hcellAt loc, ite_eq_right (Nat.ne_of_lt hlocLt), ite_eq_right hne]; exact hcl'
    have hed' : 0 < edgeCount (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')) l := by
      have h1 := Own.Rc.refsIn_fields_le hcl'' l; have h2 := Own.Rc.refsIn_pos hmem; omega
    rw [hd'] at hbl'; omega
  -- `AllocBytes context lists'` is a subset of `AllocBytes context lists`!
  have hsubLists : ∀ c a, a ∈ lists' c → a ∈ lists c := by
    intro c a ha
    rcases hstep with ⟨hhead, hother, _⟩ | ⟨_, rfl, _, _⟩
    · by_cases hce : c = cls'
      · subst hce; rw [hhead]; exact List.mem_cons_of_mem _ ha
      · rw [hother c hce] at ha; exact ha
    · exact ha
  have hfr' : MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls' y ∨
      CellBytes slotA.address slotA.cls y) :=
    hfr.mono (fun y hy => by
      rcases hy with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
      · exact Or.inl (allocBytes_sub hsubLists y h4))
  let addrs' := placeAddr addresses heap.size b
  have hfields_live' : ∀ loc r bd child,
      (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')).cell? loc = some (.live r .dyn bd) →
      .loc child ∈ bd.fields →
      ∃ cr cb, (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')).cell? child = some (.live cr .dyn cb) := by
    intro loc r bd child hcl' hmem
    rw [hcellAt loc] at hcl'
    by_cases h1 : loc = heap.size
    · subst h1; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl'
      rcases hcl' with ⟨_, _, rfl⟩; exact hfieldsLive child hmem
    · simp only [h1, ↓reduceIte] at hcl'
      by_cases h2 : loc = l
      · simp [h2] at hcl'
      · simp only [h2, ↓reduceIte] at hcl'
        obtain ⟨cr, cb, hch⟩ := h.idle.fields_live loc r bd child hcl' hmem
        have hchNe := hlive_ne_l loc r bd hcl' h2 child hmem
        have hchLt := Own.Proof.cell?_some hch
        exact ⟨cr, cb, by rw [hcellAt child, if_neg (Nat.ne_of_lt hchLt), if_neg hchNe]; exact hch⟩
  -- Build `slots1` (marking `slotA` as `.free`), then install `b` as `.live heap.size`.
  obtain ⟨idxA, hidxALt, hslotAEq⟩ := List.getElem_of_mem hsmA
  have hidxA : slots[idxA]? = some slotA := by rw [List.getElem?_eq_getElem hidxALt, hslotAEq]
  have hnotFreeA : slotA.address ∉ lists slotA.cls := fun hm => by
    have := (h.idle.free_exact slotA hsmA).mpr hm; rw [hskA] at this; cases this
  have hnotFreeA' : slotA.address ∉ lists' slotA.cls := fun hm => hnotFreeA (hsubLists _ _ hm)
  have hlive_other : ∀ (s : Slot) (loc : Nat), s ∈ slots → s.kind = .live loc →
      s.address ≠ slotA.address →
      (s.address.toNat + classBytes s.cls ≤ b.toNat ∨ b.toNat + classBytes cls' ≤ s.address.toNat) →
      ∃ r bd, (Own.Rc.reusedHeap heap l (Own.Plain.arrBody vs')).cell? loc = some (.live r .dyn bd) ∧
        addrs' loc = some s.address ∧ UnifiedLiveCell addrs' mem' s.address r s.cls bd := by
    intro s loc hs hlk hneA hdisjB
    obtain ⟨r, bd, hcl0, hal0, hlc0⟩ := h.idle.slot_live s hs loc hlk
    have hlocNe : loc ≠ l := fun e => by
      subst e; exact hneA (Option.some.inj (hal0.symm.trans haA))
    have hlocLt : loc < heap.size := Own.Proof.cell?_some hcl0
    have hbdOk := hHok loc r .dyn bd hcl0
    have hcongr : ∀ v ∈ bd.fields, valueWord addrs' v = valueWord addresses v := by
      intro v hv
      apply placeAddr_old
      cases v with
      | loc k => have hk : k < loc := hbdOk.2.2.2.2 k hv; show k < heap.size; omega
      | lit _ | ctor0 _ | erased => trivial
    have halloc_s := h.idle.slot_allocated hs (by rw [hlk]; intro hc'; cases hc')
    have hdisjA := h.idle.slot_disjoint_of_ne hs hsmA hneA
    refine ⟨r, bd, by rw [hcellAt loc, ite_eq_right (Nat.ne_of_lt hlocLt), ite_eq_right hlocNe]; exact hcl0,
      by simp [addrs', placeAddr, Nat.ne_of_lt hlocLt, hal0], ?_⟩
    exact (hlc0.map_congr hcongr).frame hfr' (fun y hy1 hy2 ht => by
      rcases ht with hal | hcbB | hcbA
      · exact halloc_s.not_allocBytes h.toArrayAllocator y hy1 hy2 hal
      · unfold CellBytes at hcbB; rcases hdisjB with hd | hd <;> omega
      · unfold CellBytes at hcbA; rcases hdisjA with hd | hd <;> omega)
  have hcellB : UnifiedLiveCell addrs' mem' b 1 cls' (Own.Plain.arrBody vs') :=
    .arr rfl hne k hk cap' ws' hac' (listRel_arrElemRel_placeAddr hrel' hvb')
  rcases hstep with ⟨hhead, hother, rfl⟩ | ⟨hempty, rfl, rfl, rfl⟩
  · -- Free-list pop for `b`, then recycle `slotA`!
    obtain ⟨slotB, hsmB, rfl, rfl, hfkB⟩ := h.idle.free_placed cls' b (by rw [hhead]; exact List.mem_cons_self)
    obtain ⟨idxB, hidxBLt, hslotBEq⟩ := List.getElem_of_mem hsmB
    have hidxB : slots[idxB]? = some slotB := by rw [List.getElem?_eq_getElem hidxBLt, hslotBEq]
    have hABne : slotA.address ≠ slotB.address := fun e => by
      have := h.idle.slot_unique_by_address hsmA hsmB e; subst this; rw [hskA] at hfkB; cases hfkB
    have hidxNe : idxA ≠ idxB := fun e => by
      subst e; rw [hidxA] at hidxB; cases hidxB; exact hABne rfl
    let slots1 := setSlot slots idxA slotA .free
    have hidxB1 : slots1[idxB]? = some slotB := by
      simp [slots1, setSlot, List.getElem?_set_ne hidxNe, hidxB]
    let slots' := setSlot slots1 idxB slotB (.live heap.size)
    have hmem_cases : ∀ s ∈ slots',
        s = { slotB with kind := .live heap.size } ∨
        s = { slotA with kind := .free } ∨
        (s ∈ slots ∧ s.address ≠ slotA.address ∧ s.address ≠ slotB.address) := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have hlen : slots'.length = slots.length := by simp [slots', slots1, setSlot]
      have hjlt : j < slots.length := by omega
      by_cases hjB : j = idxB
      · subst hjB; left; simp [slots', setSlot]
      · by_cases hjA : j = idxA
        · subst hjA; right; left
          simp [slots', slots1, setSlot, List.getElem_set_ne (Ne.symm hjB)]
        · right; right
          have hge : slots'[j]'hj = slots[j]'hjlt := by
            simp [slots', slots1, setSlot, List.getElem_set_ne (Ne.symm hjB),
              List.getElem_set_ne (Ne.symm hjA)]
          rw [hge]
          refine ⟨List.getElem_mem hjlt,
            fun e => hjA (h.idle.slots_eq_of_address (List.getElem?_eq_getElem hjlt) hidxA e),
            fun e => hjB (h.idle.slots_eq_of_address (List.getElem?_eq_getElem hjlt) hidxB e)⟩
    have hmemA' : { slotA with kind := .free } ∈ slots' :=
      setSlot_mem_other hidxB1 (setSlot_mem_self hidxA)
        (fun e => by
          have : ({ slotA with kind := .free } : Slot).address = slotB.address := congrArg Slot.address e
          exact hABne this)
    have hmemB' : { slotB with kind := .live heap.size } ∈ slots' := setSlot_mem_self hidxB1
    have hmemOther' : ∀ s ∈ slots, s ≠ slotA → s ≠ slotB → s ∈ slots' := fun s hs h1 h2 =>
      setSlot_mem_other hidxB1 (setSlot_mem_other hidxA hs h1) h2
    have hnodupB := h.idle.free_distinct slotB.cls
    rw [hhead] at hnodupB
    have hnotTailB : slotB.address ∉ lists' slotB.cls := (List.nodup_cons.mp hnodupB).1
    refine ⟨slots', {
      idle := {
        balance := by simpa [unifiedCursorTokens] using hbal'
        fields_live := hfields_live'
        bounds := h.idle.bounds
        slot_valid := fun s hs => by
          rcases hmem_cases s hs with rfl | rfl | ⟨hso, _, _⟩
          · exact h.idle.slot_valid slotB hsmB
          · exact h.idle.slot_valid slotA hsmA
          · exact h.idle.slot_valid s hso
        slot_disjoint := fun i j si sj hi hj hij => by
          have hlen : slots'.length = slots.length := by simp [slots', slots1, setSlot]
          have hilt : i < slots.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
          have hjlt : j < slots.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
          have hget : ∀ (k : Nat) (sk : Slot) (hk : k < slots.length),
              slots'[k]? = some sk → sk.address = slots[k].address ∧ sk.cls = slots[k].cls := by
            intro k sk hk hsk'
            have he := Option.some.inj ((List.getElem?_eq_getElem (by rw [hlen]; exact hk)).symm.trans hsk')
            rw [← he]; by_cases h1 : k = idxB
            · subst h1; simp [slots', setSlot, hslotBEq]
            · by_cases h2 : k = idxA
              · subst h2; simp [slots', slots1, setSlot, List.getElem_set_ne (Ne.symm h1), hslotAEq]
              · simp [slots', slots1, setSlot, List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h2)]
          have hsi := hget i si hilt hi
          have hsj := hget j sj hjlt hj
          rw [hsi.1, hsi.2, hsj.1, hsj.2]
          exact h.idle.slot_disjoint i j slots[i] slots[j]
            (List.getElem?_eq_getElem hilt) (List.getElem?_eq_getElem hjlt) hij
        slot_accounted := fun n hn1 hn2 => by
          obtain ⟨s, hso, h1, h2⟩ := h.idle.slot_accounted n hn1 hn2
          by_cases h1' : s = slotA
          · rw [h1'] at h1 h2; exact ⟨{ slotA with kind := .free }, hmemA', h1, h2⟩
          · by_cases h2' : s = slotB
            · rw [h2'] at h1 h2; exact ⟨{ slotB with kind := .live heap.size }, hmemB', h1, h2⟩
            · exact ⟨s, hmemOther' s hso h1' h2', h1, h2⟩
        slot_live := fun s hs loc hlk => by
          rcases hmem_cases s hs with rfl | rfl | ⟨hso, hneA, hneB⟩
          · simp only [SlotKind.live.injEq] at hlk; subst hlk
            exact ⟨1, Own.Plain.arrBody vs', by rw [hcellAt heap.size]; simp,
              by simp [addrs', placeAddr], hcellB⟩
          · cases hlk
          · exact hlive_other s loc hso hlk hneA (h.idle.slot_disjoint_of_ne hso hsmB hneB)
        placed := fun loc r m bd hcl' => by
          rw [hcellAt loc] at hcl'
          by_cases h1 : loc = heap.size
          · subst h1; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl'
            exact ⟨hcl'.2.1.symm, { slotB with kind := .live heap.size }, hmemB', rfl⟩
          · simp only [h1, ↓reduceIte] at hcl'
            by_cases h2 : loc = l
            · simp [h2] at hcl'
            · simp only [h2, ↓reduceIte] at hcl'
              obtain ⟨rfl, s, hso, hlk⟩ := h.idle.placed loc r m bd hcl'
              have hne1 : s ≠ slotA := fun e => by subst e; rw [hskA] at hlk; cases hlk; exact h2 rfl
              have hne2 : s ≠ slotB := fun e => by subst e; rw [hfkB] at hlk; cases hlk
              exact ⟨rfl, s, hmemOther' s hso hne1 hne2, hlk⟩
        slot_pending := fun s hs loc suf pred hpk => by
          rcases hmem_cases s hs with rfl | rfl | ⟨hso, _, _⟩
          · cases hpk
          · cases hpk
          · have hd := h.idle.slot_pending s hso loc suf pred hpk
            have hne' : loc ≠ l := fun e => by subst e; rw [hc] at hd; cases hd
            have hlt : loc < heap.size := Own.Proof.cell?_some hd
            rw [hcellAt loc, if_neg (Nat.ne_of_lt hlt), if_neg hne']; exact hd
        cursors := trivial
        cursor_distinct := List.nodup_nil
        cursors_placed := fun _ _ _ heq => by simp at heq
        pending_exact := fun s hs loc suf pred => by
          constructor
          · intro hpk
            rcases hmem_cases s hs with rfl | rfl | ⟨hso, _, _⟩
            · cases hpk
            · cases hpk
            · exact (h.idle.pending_exact s hso loc suf pred).mp hpk
          · rintro ⟨_, _, _, heq, _⟩; simp at heq
        free_exact := fun s hs => by
          rcases hmem_cases s hs with rfl | rfl | ⟨hso, hneA, hneB⟩
          · constructor
            · intro hc'; cases hc'
            · intro hm
              by_cases hce : slotB.cls = slotA.cls
              · simp only [pushFree, hce, ite_true, List.mem_cons] at hm
                rcases hm with heq | hm'
                · exact absurd heq.symm hABne
                · rw [← hce] at hm'; exact absurd hm' hnotTailB
              · simp only [pushFree, hce, ite_false] at hm; exact absurd hm hnotTailB
          · simp [pushFree]
          · constructor
            · intro hfk'
              have hm := (h.idle.free_exact s hso).mp hfk'
              have hm' : s.address ∈ lists' s.cls := by
                by_cases hce : s.cls = slotB.cls
                · rw [hce] at hm ⊢; rw [hhead] at hm
                  rcases List.mem_cons.mp hm with heq | hm1
                  · exact absurd heq hneB
                  · exact hm1
                · rw [hother s.cls hce]; exact hm
              by_cases hce : s.cls = slotA.cls
              · simp only [pushFree, hce, ite_true, List.mem_cons]; exact Or.inr (by rwa [← hce])
              · simp [pushFree, hce, hm']
            · intro hm
              apply (h.idle.free_exact s hso).mpr
              by_cases hce : s.cls = slotA.cls
              · simp only [pushFree, hce, ite_true, List.mem_cons] at hm
                rcases hm with heq | hm'
                · exact absurd heq hneA
                · exact hsubLists s.cls s.address (by rwa [hce])
              · simp only [pushFree, hce, ite_false] at hm
                exact hsubLists s.cls s.address hm
        free_distinct := halloc'.free_distinct
        free_placed := fun c a ha => by
          by_cases hce : c = slotA.cls
          · subst hce; simp only [pushFree, ite_true, List.mem_cons] at ha
            rcases ha with rfl | ha'
            · exact ⟨{ slotA with kind := .free }, hmemA', rfl, rfl, rfl⟩
            · obtain ⟨s, hso, rfl, hcs, hfk'⟩ := h.idle.free_placed slotA.cls a (hsubLists _ _ ha')
              have hne1 : s ≠ slotA := fun e => by rw [e] at ha'; exact hnotFreeA' ha'
              have hne2 : s ≠ slotB := fun e => by
                rw [e] at ha' hcs; rw [← hcs] at ha'; exact hnotTailB ha'
              exact ⟨s, hmemOther' s hso hne1 hne2, rfl, hcs, hfk'⟩
          · simp only [pushFree, hce, ite_false] at ha
            obtain ⟨s, hso, rfl, hcs, hfk'⟩ := h.idle.free_placed c a (hsubLists _ _ ha)
            have hne1 : s ≠ slotA := fun e => by rw [e] at hcs; exact hce hcs.symm
            have hne2 : s ≠ slotB := fun e => by rw [e] at ha hcs; rw [← hcs] at ha; exact hnotTailB ha
            exact ⟨s, hmemOther' s hso hne1 hne2, rfl, hcs, hfk'⟩
        free_chains := halloc'.free_chains
        free_heads := halloc'.free_heads
        head_writable := halloc'.head_writable
        context_lower := h.idle.context_lower
        context_fit := h.idle.context_fit
        context_before := h.idle.context_before
      }
      bump_aligned := halloc'.bump_aligned
      bump_word := halloc'.bump_word
      limit_word := halloc'.limit_word
      bump_writable := halloc'.bump_writable
      arena_access := halloc'.arena_access
    }⟩
  · -- Bump advance for `b = bump`, then recycle `slotA`!
    have hbb := halloc'.base_le_bump
    have hbl := halloc'.bump_le_limit
    have hlf := halloc'.limit_fit
    have hb := h.idle.bounds
    have hbn' : (b + UInt64.ofNat (classBytes cls')).toNat = b.toNat + classBytes cls' := by
      have hcwm := classWords_le_max hclsMax
      rw [IxCC.Rt.Rc.maxCellWords_eq] at hcwm
      have : classBytes cls' = 8 * classWords cls' := rfl
      exact addr_toNat (by omega)
    let newSlot : Slot := { address := b, cls := cls', kind := .live heap.size }
    let slots1 := setSlot slots idxA slotA .free
    let slots' := slots1 ++ [newSlot]
    have hmem_cases : ∀ s ∈ slots',
        s = newSlot ∨ s = { slotA with kind := .free } ∨ (s ∈ slots ∧ s.address ≠ slotA.address) := by
      intro s hs
      simp only [slots', List.mem_append, List.mem_singleton] at hs
      rcases hs with hs1 | rfl
      · rcases setSlot_mem_cases h.idle hidxA hs1 with rfl | ⟨hso, hne⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hso, hne⟩)
      · exact Or.inl rfl
    have hmemA' : { slotA with kind := .free } ∈ slots' := List.mem_append_left _ (setSlot_mem_self hidxA)
    have hmemB' : newSlot ∈ slots' := List.mem_append_right _ List.mem_cons_self
    have hmemOther' : ∀ s ∈ slots, s ≠ slotA → s ∈ slots' := fun s hs h1 =>
      List.mem_append_left _ (setSlot_mem_other hidxA hs h1)
    have hABne : slotA.address ≠ b := by
      have hv := h.idle.slot_valid slotA hsmA
      have h8 := h.idle.slot_bytes_pos hsmA
      intro e; rw [e] at hv; omega
    refine ⟨slots', {
      idle := {
        balance := by simpa [unifiedCursorTokens] using hbal'
        fields_live := hfields_live'
        bounds := ⟨hbb, hbl, hlf⟩
        slot_valid := fun s hs => by
          rcases hmem_cases s hs with rfl | rfl | ⟨hso, _⟩
          · exact ⟨hcls1, hclsMax, h.bump_aligned, hcellB.nonzero, hb.1,
              by simp only [newSlot]; rw [hbn']; exact Nat.le_refl _⟩
          · have hv := h.idle.slot_valid slotA hsmA
            exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, by simp only []; rw [hbn']; omega⟩
          · have hv := h.idle.slot_valid s hso
            exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, by rw [hbn']; omega⟩
        slot_disjoint := fun i j si sj hi hj hij => by
          have hlen1 : slots1.length = slots.length := by simp [slots1, setSlot]
          have hget1 : ∀ (k : Nat) (sk : Slot) (hk : k < slots.length),
              slots1[k]? = some sk → sk.address = slots[k].address ∧ sk.cls = slots[k].cls := by
            intro k sk hk hsk'
            have he := Option.some.inj ((List.getElem?_eq_getElem (by rw [hlen1]; exact hk)).symm.trans hsk')
            rw [← he]; by_cases h1 : k = idxA
            · subst h1; simp [slots1, setSlot, hslotAEq]
            · simp [slots1, setSlot, List.getElem_set_ne (Ne.symm h1)]
          by_cases hi' : i < slots.length
          · rw [List.getElem?_append_left (by omega)] at hi
            have hsi := hget1 i si hi' hi
            by_cases hj' : j < slots.length
            · rw [List.getElem?_append_left (by omega)] at hj
              have hsj := hget1 j sj hj' hj
              rw [hsi.1, hsi.2, hsj.1, hsj.2]
              exact h.idle.slot_disjoint i j slots[i] slots[j]
                (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj') hij
            · have hje : j = slots.length := by
                have hlt := (List.getElem?_eq_some_iff.mp hj).1
                simp [slots', hlen1] at hlt; omega
              subst hje; simp [slots', hlen1] at hj; subst hj
              rw [hsi.1, hsi.2]
              exact Or.inl (h.idle.slot_valid slots[i] (List.getElem_mem hi')).2.2.2.2.2
          · have hie : i = slots.length := by
              have hlt := (List.getElem?_eq_some_iff.mp hi).1
              simp [slots', hlen1] at hlt; omega
            subst hie; simp [slots', hlen1] at hi; subst hi
            have hj' : j < slots.length := by
              have hlt := (List.getElem?_eq_some_iff.mp hj).1
              simp [slots', hlen1] at hlt; omega
            rw [List.getElem?_append_left (by omega)] at hj
            have hsj := hget1 j sj hj' hj
            rw [hsj.1, hsj.2]
            exact Or.inr (h.idle.slot_valid slots[j] (List.getElem_mem hj')).2.2.2.2.2
        slot_accounted := fun n hn1 hn2 => by
          rw [hbn'] at hn2
          by_cases hlt : n < b.toNat
          · obtain ⟨s, hso, h1, h2⟩ := h.idle.slot_accounted n hn1 hlt
            by_cases heq : s = slotA
            · rw [heq] at h1 h2; exact ⟨{ slotA with kind := .free }, hmemA', h1, h2⟩
            · exact ⟨s, hmemOther' s hso heq, h1, h2⟩
          · exact ⟨newSlot, hmemB', by simp only [newSlot]; omega, by simp only [newSlot]; omega⟩
        slot_live := fun s hs loc hlk => by
          rcases hmem_cases s hs with rfl | rfl | ⟨hso, hneA⟩
          · simp only [newSlot, SlotKind.live.injEq] at hlk; subst hlk
            exact ⟨1, Own.Plain.arrBody vs', by rw [hcellAt heap.size]; simp,
              by simp [addrs', placeAddr, newSlot], hcellB⟩
          · cases hlk
          · exact hlive_other s loc hso hlk hneA (Or.inl (h.idle.slot_valid s hso).2.2.2.2.2)
        placed := fun loc r m bd hcl' => by
          rw [hcellAt loc] at hcl'
          by_cases h1 : loc = heap.size
          · subst h1; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl'
            exact ⟨hcl'.2.1.symm, newSlot, hmemB', rfl⟩
          · simp only [h1, ↓reduceIte] at hcl'
            by_cases h2 : loc = l
            · simp [h2] at hcl'
            · simp only [h2, ↓reduceIte] at hcl'
              obtain ⟨rfl, s, hso, hlk⟩ := h.idle.placed loc r m bd hcl'
              have hne1 : s ≠ slotA := fun e => by subst e; rw [hskA] at hlk; cases hlk; exact h2 rfl
              exact ⟨rfl, s, hmemOther' s hso hne1, hlk⟩
        slot_pending := fun s hs loc suf pred hpk => by
          rcases hmem_cases s hs with rfl | rfl | ⟨hso, _⟩
          · cases hpk
          · cases hpk
          · have hd := h.idle.slot_pending s hso loc suf pred hpk
            have hne' : loc ≠ l := fun e => by subst e; rw [hc] at hd; cases hd
            have hlt : loc < heap.size := Own.Proof.cell?_some hd
            rw [hcellAt loc, if_neg (Nat.ne_of_lt hlt), if_neg hne']; exact hd
        cursors := trivial
        cursor_distinct := List.nodup_nil
        cursors_placed := fun _ _ _ heq => by simp at heq
        pending_exact := fun s hs loc suf pred => by
          constructor
          · intro hpk
            rcases hmem_cases s hs with rfl | rfl | ⟨hso, _⟩
            · cases hpk
            · cases hpk
            · exact (h.idle.pending_exact s hso loc suf pred).mp hpk
          · rintro ⟨_, _, _, heq, _⟩; simp at heq
        free_exact := fun s hs => by
          rcases hmem_cases s hs with rfl | rfl | ⟨hso, hneA⟩
          · constructor
            · intro hc'; cases hc'
            · intro hm
              by_cases hce : cls' = slotA.cls
              · simp only [newSlot, pushFree, hce, ite_true, List.mem_cons] at hm
                rcases hm with heq | hm'
                · exact absurd heq.symm hABne
                · rw [← hce, hempty] at hm'; cases hm'
              · simp only [newSlot, pushFree, hce, ite_false, hempty] at hm; cases hm
          · simp [pushFree]
          · constructor
            · intro hfk'
              have hm := (h.idle.free_exact s hso).mp hfk'
              by_cases hce : s.cls = slotA.cls
              · simp only [pushFree, hce, ite_true, List.mem_cons]; exact Or.inr (by rwa [← hce])
              · simp [pushFree, hce, hm]
            · intro hm
              apply (h.idle.free_exact s hso).mpr
              by_cases hce : s.cls = slotA.cls
              · simp only [pushFree, hce, ite_true, List.mem_cons] at hm
                rcases hm with heq | hm'
                · exact absurd heq hneA
                · rwa [hce]
              · simp only [pushFree, hce, ite_false] at hm; exact hm
        free_distinct := halloc'.free_distinct
        free_placed := fun c a ha => by
          by_cases hce : c = slotA.cls
          · subst hce; simp only [pushFree, ite_true, List.mem_cons] at ha
            rcases ha with rfl | ha'
            · exact ⟨{ slotA with kind := .free }, hmemA', rfl, rfl, rfl⟩
            · obtain ⟨s, hso, rfl, hcs, hfk'⟩ := h.idle.free_placed slotA.cls a ha'
              have hne1 : s ≠ slotA := fun e => by rw [e] at ha'; exact hnotFreeA ha'
              exact ⟨s, hmemOther' s hso hne1, rfl, hcs, hfk'⟩
          · simp only [pushFree, hce, ite_false] at ha
            obtain ⟨s, hso, rfl, hcs, hfk'⟩ := h.idle.free_placed c a ha
            have hne1 : s ≠ slotA := fun e => by rw [e] at hcs; exact hce hcs.symm
            exact ⟨s, hmemOther' s hso hne1, rfl, hcs, hfk'⟩
        free_chains := halloc'.free_chains
        free_heads := halloc'.free_heads
        head_writable := halloc'.head_writable
        context_lower := h.idle.context_lower
        context_fit := h.idle.context_fit
        context_before := h.idle.context_before
      }
      bump_aligned := halloc'.bump_aligned
      bump_word := halloc'.bump_word
      limit_word := halloc'.limit_word
      bump_writable := halloc'.bump_writable
      arena_access := halloc'.arena_access
    }⟩

end IxCC.Rt.Rc.Array
