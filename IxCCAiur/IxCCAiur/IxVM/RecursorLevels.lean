import IxCCAiur.IxVM.LevelReading
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCK.Kernel.Audit.Axioms

/-! # The recursor universe permutation, including undeclared positions

Large elimination introduces one extra universe. The position of
that variable is zero in the record and last in the block’s numbering.
Indices above the extended list must remain out of range.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.RecursorLevels

open Ix.Kernel Ix.Kernel.Reader Wire IxonWire ClaimVerify WireLift

theorem remap (n i : Nat) : remapLargeParam n i = recParam (n :: List.range n) i := by
  cases i with
  | zero => rfl
  | succ k =>
    rw [remapLargeParam, recParam, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    by_cases h : k < n
    · rw [Nat.ble_eq_true_of_le h, List.getElem?_range h]
      rfl
    · have test : Nat.ble (k+1) n = false := Bool.eq_false_iff.mpr fun eq => h (Nat.le_of_ble_eq_true eq)
      rw [test, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
      rfl

theorem undeclared {n i : Nat} (h : n < i) : remapLargeParam n i = i := by
  rw [remap, recParam, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  simpa using h

theorem binderParams (n : Nat) (ps : NatList) :
    remapLargeParamNatList n ps = (natListToList ps).map (recParam (n :: List.range n)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [remapLargeParamNatList, natListToList, List.map_cons, remap, ih]

theorem convert (n : Nat) (u : Ixon.Univ) :
    remapLargeElimLevel n (wUnivToLevel (ofIxonUniv u)) =
      convUniv (recParam (n :: List.range n)) u := by
  induction u <;> simp_all only [ofIxonUniv, wUnivToLevel, convUniv, remapLargeElimLevel, remap]

private theorem positional (n : Nat) : recParam (List.range n) = id := by
  funext i
  rw [recParam, List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]; rfl

/-- The wire table is read with exactly the parameter order supplied
    by the compiled checker’s recursor header, for any two level counts. -/
theorem map_levels (n l : Nat) (us : List Ixon.Univ) :
    mapWUnivsRec (Nat.beq l (n+1)) n (us.map ofIxonUniv) =
      us.map (convUniv (recParam (recLevelParams n l))) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons, mapWUnivsRec, ih, List.map_cons]
    unfold recLevelParams
    cases Nat.beq l (n+1) with
    | false => simp only [Bool.false_eq_true, ite_false, PrimEqnsBridge.levelParamsRange_eq,
        positional, LevelReading.convert]
    | true => simp only [ite_true, PrimEqnsBridge.levelParamsRange_eq, convert]

theorem parameters {n l : Nat} (count : l = n ∨ l = n+1) :
    recLevelParams n l = recLps (decide (l = n+1)) (List.range n) := by
  rcases count with rfl | rfl <;>
    simp [recLevelParams, recLps, PrimEqnsBridge.levelParamsRange_eq, Nat.beq_eq]

theorem lookup_eq {s : ByteList} {pc : ParsedWConst} {c : Ixon.Constant}
    (bytes : ByteListOk s) (read : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c) (n l i : Nat) :
    idxLevelLookup (buildIdxLevelTree (mapWUnivsRec (Nat.beq l (n+1)) n (ofIxonConstant c).univs)) i =
      (c.univs[i]?).map (convUniv (recParam (recLevelParams n l))) := by
  have bound := LevelReading.tableLength_lt bytes read
  rw [← projected] at bound
  simp only [ofIxonConstant, List.length_map, Array.length_toList] at bound
  simp only [ofIxonConstant, map_levels]
  rw [LevelReading.lookup_tree (by simpa only [List.length_map, Array.length_toList] using Nat.le_of_lt bound), List.getElem?_map, Array.getElem?_toList]

theorem resolve_eq {s : ByteList} {pc : ParsedWConst} {c : Ixon.Constant}
    (bytes : ByteListOk s) (read : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c) (n l : Nat) (us : List UInt64) :
    resolveUnivIdxsTree (buildIdxLevelTree (mapWUnivsRec (Nat.beq l (n+1)) n (ofIxonConstant c).univs))
      (natListOfUInt64List us) =
      us.mapM (fun i => (c.univs[i.toNat]?).map (convUniv (recParam (recLevelParams n l)))) := by
  induction us with
  | nil => rfl
  | cons i us ih =>
    rw [natListOfUInt64List, resolveUnivIdxsTree, lookup_eq bytes read projected, ih, List.mapM_cons]
    cases (c.univs[i.toNat]?).map (convUniv (recParam (recLevelParams n l))) <;>
      cases us.mapM (fun i => (c.univs[i.toNat]?).map (convUniv (recParam (recLevelParams n l)))) <;> rfl

#guard_kernel_axioms resolve_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms binderParams [propext]

/-- The first out-of-range variable cannot alias the elimination variable. -/
theorem firstInvalid (n : Nat) :
    remapLargeElimLevel n (.param (n + 1)) = .param (n + 1) := by
  rw [remapLargeElimLevel, undeclared (Nat.lt_succ_self n)]

#guard remapLargeParamNatList 2 (.cons 0 (.cons 1 (.cons 2 (.cons 3 .nil)))) == [2, 0, 1, 3]
#guard mapWUnivsRec true 0 [.var 0, .var 1, .var 2] == [.param 0, .param 1, .param 2]
#guard mapWUnivsRec false 2 [.var 0, .var 1, .var 2] == [.param 0, .param 1, .param 2]

end IxCCAiur.IxVM.RecursorLevels
