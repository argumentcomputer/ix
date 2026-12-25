import IxCCAiur.Compression.WireBridge.OodEval

/-! # The lookup constraints as algebra (`WireBridge.OodAlg`)

The lookup constraints of a circuit are identities between triples of extension elements, the
coordinates of an element of the cubic extension, multiplied as the basis `1, Y, Y²` with
`Y³ = Y + 1` prescribes. `T3` is that ring over the field model `Fp3Model`.

For one group of lookups with messages `m_0, …, m_{s-1}` and multiplicities `c_0, …, c_{s-1}`,
CertiFRI computes `(∏_j m_j) * diff - ∑_j c_j * ∏_{i ≠ j} m_i` from indexed folds
(`groupConstraint`); the mirror keeps the running pair `(∏_{i<t} m_i, ∑_{j<t} c_j ∏_{i<t, i≠j} m_i)`
and adds one lookup at a time (`logupStepsFold`). `incr_eq` and `certVal_eq` show that both
are the same pair of a product and a sum, in any commutative ring.
-/

set_option autoImplicit false

namespace WireBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-! ## The ring of coordinate triples -/

/-- `y0 + y1 * Y + y2 * Y²` with `Y³ = Y + 1`, over the field model. -/
@[ext]
structure T3 where
  y0 : Fp3Model
  y1 : Fp3Model
  y2 : Fp3Model

namespace T3

instance : Zero T3 := ⟨⟨0, 0, 0⟩⟩
instance : One T3 := ⟨⟨1, 0, 0⟩⟩
instance : Add T3 := ⟨fun a b => ⟨a.y0 + b.y0, a.y1 + b.y1, a.y2 + b.y2⟩⟩
instance : Sub T3 := ⟨fun a b => ⟨a.y0 - b.y0, a.y1 - b.y1, a.y2 - b.y2⟩⟩
instance : Neg T3 := ⟨fun a => ⟨-a.y0, -a.y1, -a.y2⟩⟩
instance : Mul T3 := ⟨fun a b =>
  ⟨a.y0 * b.y0 + a.y1 * b.y2 + a.y2 * b.y1,
   a.y0 * b.y1 + a.y1 * b.y0 + a.y1 * b.y2 + a.y2 * b.y1 + a.y2 * b.y2,
   a.y0 * b.y2 + a.y1 * b.y1 + a.y2 * b.y0 + a.y2 * b.y2⟩⟩

@[simp] theorem zero_y0 : (0 : T3).y0 = 0 := rfl
@[simp] theorem zero_y1 : (0 : T3).y1 = 0 := rfl
@[simp] theorem zero_y2 : (0 : T3).y2 = 0 := rfl
@[simp] theorem one_y0 : (1 : T3).y0 = 1 := rfl
@[simp] theorem one_y1 : (1 : T3).y1 = 0 := rfl
@[simp] theorem one_y2 : (1 : T3).y2 = 0 := rfl
@[simp] theorem add_y0 (a b : T3) : (a + b).y0 = a.y0 + b.y0 := rfl
@[simp] theorem add_y1 (a b : T3) : (a + b).y1 = a.y1 + b.y1 := rfl
@[simp] theorem add_y2 (a b : T3) : (a + b).y2 = a.y2 + b.y2 := rfl
@[simp] theorem sub_y0 (a b : T3) : (a - b).y0 = a.y0 - b.y0 := rfl
@[simp] theorem sub_y1 (a b : T3) : (a - b).y1 = a.y1 - b.y1 := rfl
@[simp] theorem sub_y2 (a b : T3) : (a - b).y2 = a.y2 - b.y2 := rfl
@[simp] theorem neg_y0 (a : T3) : (-a).y0 = -a.y0 := rfl
@[simp] theorem neg_y1 (a : T3) : (-a).y1 = -a.y1 := rfl
@[simp] theorem neg_y2 (a : T3) : (-a).y2 = -a.y2 := rfl
@[simp] theorem mul_y0 (a b : T3) : (a * b).y0 = a.y0 * b.y0 + a.y1 * b.y2 + a.y2 * b.y1 := rfl
@[simp] theorem mul_y1 (a b : T3) :
    (a * b).y1 = a.y0 * b.y1 + a.y1 * b.y0 + a.y1 * b.y2 + a.y2 * b.y1 + a.y2 * b.y2 := rfl
@[simp] theorem mul_y2 (a b : T3) :
    (a * b).y2 = a.y0 * b.y2 + a.y1 * b.y1 + a.y2 * b.y0 + a.y2 * b.y2 := rfl

instance : CommRing T3 where
  add_assoc a b c := by
    ext <;> simp only [add_y0, add_y1, add_y2] <;> ring_nf
  zero_add a := by
    ext <;> simp only [add_y0, add_y1, add_y2, zero_y0, zero_y1, zero_y2] <;> ring_nf
  add_zero a := by
    ext <;> simp only [add_y0, add_y1, add_y2, zero_y0, zero_y1, zero_y2] <;> ring_nf
  nsmul := nsmulRec
  add_comm a b := by
    ext <;> simp only [add_y0, add_y1, add_y2] <;> ring_nf
  zsmul := zsmulRec
  neg_add_cancel a := by
    ext <;> simp only [add_y0, add_y1, add_y2, neg_y0, neg_y1, neg_y2, zero_y0, zero_y1, zero_y2] <;> ring_nf
  sub_eq_add_neg a b := by
    ext <;> simp only [sub_y0, sub_y1, sub_y2, add_y0, add_y1, add_y2, neg_y0, neg_y1, neg_y2] <;> ring_nf
  mul_assoc a b c := by
    ext <;> simp only [mul_y0, mul_y1, mul_y2] <;> ring_nf
  one_mul a := by
    ext <;> simp only [mul_y0, mul_y1, mul_y2, one_y0, one_y1, one_y2] <;> ring_nf
  mul_one a := by
    ext <;> simp only [mul_y0, mul_y1, mul_y2, one_y0, one_y1, one_y2] <;> ring_nf
  left_distrib a b c := by
    ext <;> simp only [mul_y0, mul_y1, mul_y2, add_y0, add_y1, add_y2] <;> ring_nf
  right_distrib a b c := by
    ext <;> simp only [mul_y0, mul_y1, mul_y2, add_y0, add_y1, add_y2] <;> ring_nf
  zero_mul a := by
    ext <;> simp only [mul_y0, mul_y1, mul_y2, zero_y0, zero_y1, zero_y2] <;> ring_nf
  mul_zero a := by
    ext <;> simp only [mul_y0, mul_y1, mul_y2, zero_y0, zero_y1, zero_y2] <;> ring_nf
  mul_comm a b := by
    ext <;> simp only [mul_y0, mul_y1, mul_y2] <;> ring_nf

/-- A field element as a triple: the coordinate of `1`. -/
def sc (c : Fp3Model) : T3 := ⟨c, 0, 0⟩

@[simp] theorem sc_y0 (c : Fp3Model) : (sc c).y0 = c := rfl
@[simp] theorem sc_y1 (c : Fp3Model) : (sc c).y1 = 0 := rfl
@[simp] theorem sc_y2 (c : Fp3Model) : (sc c).y2 = 0 := rfl

theorem sc_mul (c : Fp3Model) (a : T3) : sc c * a = ⟨c * a.y0, c * a.y1, c * a.y2⟩ := by
  refine T3.ext ?_ ?_ ?_ <;> simp only [mul_y0, mul_y1, mul_y2, sc_y0, sc_y1, sc_y2] <;> ring

end T3

/-! ## Folds over `List.range` -/

section Folds

variable {R : Type} [CommRing R]

theorem foldl_range_mul (g : Nat → R) : ∀ (n : Nat) (a : R),
    (List.range n).foldl (fun p i => p * g i) a = a * ∏ i ∈ Finset.range n, g i
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_range_mul g n a, List.foldl_cons,
      List.foldl_nil, Finset.prod_range_succ, mul_assoc]

theorem foldl_range_add (g : Nat → R) : ∀ (n : Nat) (a : R),
    (List.range n).foldl (fun p i => p + g i) a = a + ∑ i ∈ Finset.range n, g i
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_range_add g n a, List.foldl_cons,
      List.foldl_nil, Finset.sum_range_succ, add_assoc]

/-- The product of every factor but the `j`-th. -/
def prodExcept (f : Nat → R) (n j : Nat) : R := ∏ i ∈ Finset.range n, if i = j then 1 else f i

/-- The running pair of the mirror: the product of the messages and the sum of every
multiplicity times the product of the other messages. -/
def incrN (f c : Nat → R) : Nat → R × R
  | 0 => (1, 0)
  | n + 1 => ((incrN f c n).1 * f n, (incrN f c n).2 * f n + c n * (incrN f c n).1)

theorem incr_eq (f c : Nat → R) : ∀ n : Nat,
    incrN f c n = (∏ i ∈ Finset.range n, f i, ∑ j ∈ Finset.range n, c j * prodExcept f n j)
  | 0 => by simp [incrN]
  | n + 1 => by
    rw [incrN, incr_eq f c n]
    refine Prod.ext (by simp [Finset.prod_range_succ]) ?_
    simp only
    rw [Finset.sum_range_succ, Finset.sum_mul]
    have hlast : prodExcept f (n + 1) n = ∏ i ∈ Finset.range n, f i := by
      unfold prodExcept
      rw [Finset.prod_range_succ, ite_eq_left (rfl : n = n), mul_one]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_right (show ¬ (i = n) by simp at hi; omega)]
    have hrest : ∀ j ∈ Finset.range n, c j * prodExcept f n j * f n = c j * prodExcept f (n + 1) j :=
      fun j hj => by
        unfold prodExcept
        rw [Finset.prod_range_succ, ite_eq_right (show ¬ (n = j) by simp at hj; omega), mul_assoc]
    rw [Finset.sum_congr rfl hrest, hlast]

end Folds

end WireBridge
