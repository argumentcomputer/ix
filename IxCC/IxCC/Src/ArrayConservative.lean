import IxCC.Src.ArrayConst
import IxCC.Src.ArraySpec

/-!
# Rule F6a is conservative: the primitives compute Lean's reference definitions (lane `src-prims`)

For every bound constant (`Src.ArrConst`), the array primitive rule F6a calls (`ArrOp.eval`)
computes, on the encoding of Lean arrays in any lawful value model (`ValModel.Lawful`: a model
reads back what it builds), the encoding of what Lean 4.34.1's reference definition returns:

  `ArrOp.push.eval M [enc a, e v] = .ok (enc (a.push v))`,
  `ArrOp.get.eval M [enc a, M.nat i] = .ok (e (a.getInternal i h))`, … ,

with `enc a = M.arr (a.toList.map e)` (`encArray`, and `encBytes` over `ByteArray.data`) for any
encoding `e` of the elements. SrcEval's models (`arrayModel`, `byteArrayModel`) read towers whose
elements are not markers, so on its values F6a agrees with the reference bodies; at a bound proof
that is false, `get`/`set` trap (decision D2) where `Array.set`'s body would return the array
unchanged — no model holds such a proof. The table's stored equations (`Src.Table.arrEqnType`)
state the same facts in the kernel's language, one theorem per bound constant.
-/

set_option autoImplicit false

namespace IxCC.Src.ArrOp

open IxCC.Sem (Result ValModel)

universe u

/-- `List.dropLast` commutes with `List.map`. -/
theorem map_dropLast {β γ : Type _} (f : β → γ) : ∀ (l : List β), (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys => by
    show f x :: ((y :: ys).map f).dropLast = (x :: (y :: ys).dropLast).map f
    rw [map_dropLast f (y :: ys)]
    rfl

section

variable {V : Type} {M : ValModel V} {α : Type u}

/-- An `Array`'s encoding in a model: its elements' encodings, as an array value. -/
def encArray (M : ValModel V) (e : α → V) (a : Array α) : V := M.arr (a.toList.map e)

/-- A `ByteArray`'s encoding in a model. -/
def encBytes (M : ValModel V) (e : UInt8 → V) (b : ByteArray) : V := M.arr (b.data.toList.map e)

variable (hM : M.Lawful) (e : α → V)
include hM

theorem conservative_arrayEmptyWithCapacity (c : Nat) :
    ArrOp.empty.eval M [M.nat c] = .ok (encArray M e (Array.emptyWithCapacity (α := α) c)) := by
  simp [ArrOp.eval, encArray, hM.asNat_nat]

theorem conservative_arrayReplicate (n : Nat) (v : α) :
    ArrOp.replicate.eval M [M.nat n, e v] = .ok (encArray M e (Array.replicate n v)) := by
  simp [ArrOp.eval, encArray, hM.asNat_nat, List.map_replicate]

theorem conservative_arraySize (a : Array α) :
    ArrOp.size.eval M [encArray M e a] = .ok (M.nat a.size) := by
  simp [ArrOp.eval, encArray, hM.asArr_arr]

theorem conservative_arrayGetInternal (a : Array α) (i : Nat) (h : i < a.size) :
    ArrOp.get.eval M [encArray M e a, M.nat i] = .ok (e (a.getInternal i h)) := by
  have hi : i < a.toList.length := h
  simp only [ArrOp.eval, encArray, hM.asArr_arr, hM.asNat_nat, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some]
  rfl

theorem conservative_arrayGetInternal_trap (a : Array α) (i : Nat) (h : a.size ≤ i) :
    ArrOp.get.eval M [encArray M e a, M.nat i] = .trap := by
  have hi : a.toList.length ≤ i := h
  simp [ArrOp.eval, encArray, hM.asArr_arr, hM.asNat_nat, List.getElem?_eq_none hi]

theorem conservative_arraySet (a : Array α) (i : Nat) (v : α) (h : i < a.size) :
    ArrOp.set.eval M [encArray M e a, M.nat i, e v] = .ok (encArray M e (a.set i v h)) := by
  simp [ArrOp.eval, encArray, hM.asArr_arr, hM.asNat_nat, h, List.map_set]

theorem conservative_arrayPush (a : Array α) (v : α) :
    ArrOp.push.eval M [encArray M e a, e v] = .ok (encArray M e (a.push v)) := by
  simp [ArrOp.eval, encArray, hM.asArr_arr]

theorem conservative_arrayPop (a : Array α) :
    ArrOp.pop.eval M [encArray M e a] = .ok (encArray M e a.pop) := by
  simp only [ArrOp.eval, encArray, hM.asArr_arr, ArraySpec.pop_eq, map_dropLast]

end

section

variable {V : Type} {M : ValModel V} (hM : M.Lawful) (e : UInt8 → V)
include hM

theorem conservative_byteArrayEmptyWithCapacity (c : Nat) :
    ArrOp.empty.eval M [M.nat c] = .ok (encBytes M e (ByteArray.emptyWithCapacity c)) := by
  simp only [ArrOp.eval, encBytes, hM.asNat_nat]
  rfl

theorem conservative_byteArraySize (b : ByteArray) :
    ArrOp.size.eval M [encBytes M e b] = .ok (M.nat b.size) := by
  simp only [ArrOp.eval, encBytes, hM.asArr_arr, List.length_map]
  rfl

theorem conservative_byteArrayGet (b : ByteArray) (i : Nat) (h : i < b.size) :
    ArrOp.get.eval M [encBytes M e b, M.nat i] = .ok (e (b.get i h)) := by
  have hi : i < b.data.toList.length := h
  simp only [ArrOp.eval, encBytes, hM.asArr_arr, hM.asNat_nat, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some]
  rw [ByteArraySpec.get_eq]
  rfl

theorem conservative_byteArraySet (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    ArrOp.set.eval M [encBytes M e b, M.nat i, e v] = .ok (encBytes M e (b.set i v h)) := by
  have hi : i < b.data.toList.length := h
  have hset := ByteArraySpec.set_eq b i v h
  simp only [ByteArraySpec.toBytes] at hset
  simp only [ArrOp.eval, encBytes, hM.asArr_arr, hM.asNat_nat, List.length_map, hi,
    ↓reduceIte, hset, List.map_set]

theorem conservative_byteArrayPush (b : ByteArray) (v : UInt8) :
    ArrOp.push.eval M [encBytes M e b, e v] = .ok (encBytes M e (b.push v)) := by
  have hpush := ByteArraySpec.push_eq b v
  simp only [ByteArraySpec.toBytes] at hpush
  simp only [ArrOp.eval, encBytes, hM.asArr_arr, hpush, List.map_append, List.map_cons,
    List.map_nil]

theorem conservative_byteArrayAppend (a b : ByteArray) :
    ArrOp.append.eval M [encBytes M e a, encBytes M e b] = .ok (encBytes M e (a.append b)) := by
  have happ : (a.append b).data.toList = a.data.toList ++ b.data.toList := by
    cases a; cases b; rfl
  simp only [ArrOp.eval, encBytes, hM.asArr_arr, happ, List.map_append]

end

end IxCC.Src.ArrOp
