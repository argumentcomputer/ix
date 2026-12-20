import IxCCAiur.IxVM.WireLift
import IxCK.Kernel.Ixon.Reader
import IxCK.Kernel.Audit.Axioms

/-! # Universe lookup in a projected record

The wire parser bounds the universe table by its 32-bit count. The
seventeen radix-tree steps cover all those entries, including the root.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.LevelReading

open Wire IxonWire WireLift
open Ix.Kernel (Level)
open Ix.Kernel.Reader (convUniv)

private theorem split_eq {i j : Nat} (q : (splitQuad i).q = (splitQuad j).q)
    (r : (splitQuad i).r = (splitQuad j).r) : i = j := by
  have a := Nat.eq_of_beq_eq_true (splitQuad_complete i)
  have b := Nat.eq_of_beq_eq_true (splitQuad_complete j)
  rw [q, r] at a
  exact a.symm.trans b

private theorem lookup_insert (fuel : Nat) (t : IdxLevelTree) (i : Nat) (u : Level)
    (bound : i < 4 ^ fuel) :
    idxLevelLookup (idxLevelInsertFuel (fuel + 1) t i u) i = some u := by
  induction fuel generalizing t i with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    cases t <;> rfl
  | succ fuel ih =>
    cases i with
    | zero => cases t <;> rfl
    | succ i =>
      have smaller : (splitQuad i).q < 4 ^ fuel := by
        change i / 4 < 4 ^ fuel
        rw [Nat.pow_succ] at bound
        omega
      cases t <;> cases digit : (splitQuad i).r <;>
        rw [idxLevelInsertFuel] <;> simp only [idxLevelLookup, digit] <;>
        exact ih _ _ smaller

private theorem lookup_insert_ne (fuel : Nat) (t : IdxLevelTree) (i j : Nat)
    (u : Level) (ne : i ≠ j) :
    idxLevelLookup (idxLevelInsertFuel fuel t i u) j = idxLevelLookup t j := by
  induction fuel generalizing t i j with
  | zero => rfl
  | succ fuel ih =>
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j => cases t <;> cases digit : (splitQuad j).r <;>
          simp only [idxLevelInsertFuel, idxLevelLookup, digit]
    | succ i =>
      cases j with
      | zero => cases t <;> cases digit : (splitQuad i).r <;>
          simp only [idxLevelInsertFuel, idxLevelLookup, digit]
      | succ j =>
        have different : (splitQuad i).r = (splitQuad j).r → (splitQuad i).q ≠ (splitQuad j).q :=
          fun r q => ne (congrArg Nat.succ (split_eq q r))
        cases t <;> cases di : (splitQuad i).r <;> cases dj : (splitQuad j).r <;>
          simp only [idxLevelInsertFuel, idxLevelLookup, di, dj] <;>
          exact ih _ _ _ (different (by rw [di, dj]))

private theorem before (ls : List Level) (start i : Nat) (t : IdxLevelTree) (lt : i < start) :
    idxLevelLookup (buildIdxLevelTreeAux start t ls) i = idxLevelLookup t i := by
  induction ls generalizing start t with
  | nil => rfl
  | cons u ls ih =>
    rw [buildIdxLevelTreeAux, ih _ _ (by omega)]
    exact lookup_insert_ne 17 t start i u (by omega)

private theorem lookup_aux (ls : List Level) (start i : Nat) (t : IdxLevelTree) {u : Level}
    (slot : ls[i]? = some u) (lt : start + i < 4 ^ 16) :
    idxLevelLookup (buildIdxLevelTreeAux start t ls) (start + i) = some u := by
  induction ls generalizing start t i with
  | nil => cases slot
  | cons head ls ih =>
    cases i with
    | zero =>
      cases Option.some.inj slot
      rw [Nat.add_zero, buildIdxLevelTreeAux, before _ _ _ _ (by omega)]
      exact lookup_insert 16 t start _ lt
    | succ i =>
      rw [buildIdxLevelTreeAux, show start + (i+1) = start.succ + i by omega]
      exact ih _ i _ slot (by omega)

theorem idxLevelLookup_buildIdxLevelTree {ls : List Level} {i : Nat} {u : Level}
    (slot : ls[i]? = some u) (lt : i < 4 ^ 16) :
    idxLevelLookup (buildIdxLevelTree ls) i = some u := by
  simpa only [Nat.zero_add, buildIdxLevelTree] using lookup_aux ls 0 i .empty slot (by omega)

private theorem after (ls : List Level) (start i : Nat) (t : IdxLevelTree)
    (le : start + ls.length ≤ i) :
    idxLevelLookup (buildIdxLevelTreeAux start t ls) i = idxLevelLookup t i := by
  induction ls generalizing start t with
  | nil => rfl
  | cons u ls ih =>
    rw [List.length_cons] at le
    rw [buildIdxLevelTreeAux, ih _ _ (by omega)]
    exact lookup_insert_ne 17 t start i u (by omega)

theorem lookup_tree {ls : List Level} (bound : ls.length ≤ 4 ^ 16) (i : Nat) :
    idxLevelLookup (buildIdxLevelTree ls) i = ls[i]? := by
  cases slot : ls[i]? with
  | none =>
    have le := List.getElem?_eq_none_iff.mp slot
    rw [buildIdxLevelTree, after _ _ _ _ (by omega)]
    rfl
  | some u =>
    exact idxLevelLookup_buildIdxLevelTree slot
      (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp slot).choose bound)

theorem convert (u : Ixon.Univ) : wUnivToLevel (ofIxonUniv u) = convUniv id u := by
  induction u <;> simp_all only [ofIxonUniv, wUnivToLevel, convUniv, id_eq]

private theorem map_levels (us : List Ixon.Univ) :
    mapWUnivs (us.map ofIxonUniv) = us.map (convUniv id) := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [List.map_cons, mapWUnivs, convert, ih, List.map_cons]

private theorem parsedLength {fuel n : Nat} {s : ByteList} {res : ParseWUnivList}
    (read : parseWUnivList fuel n s = res) (ok : res.ok = true) :
    res.vals.length = n := by
  induction n generalizing s res with
  | zero => cases read; rfl
  | succ n ih =>
    rw [parseWUnivList] at read
    dsimp only at read
    split at read
    · cases read; cases ok
    split at read
    · rename_i success
      cases read
      exact congrArg Nat.succ (ih rfl success)
    · cases read; cases ok

theorem tableLength_lt {s : ByteList} {pc : ParsedWConst} (bytes : ByteListOk s)
    (read : parseWConstantWithRefs s = some pc) : pc.c.univs.length < 4 ^ 16 := by
  unfold parseWConstantWithRefs at read
  dsimp only at read
  split at read
  · cases read
  rename_i info
  obtain ⟨_, _, infoRest, _⟩ := parseWConstInfo_reads bytes rfl info
  split at read
  · cases read
  rename_i shareCount
  have shareRest := (parseTagN0Small_reads infoRest rfl shareCount).2.1
  split at read
  · cases read
  rename_i sharing
  obtain ⟨_, _, sharingRest, _⟩ := parseWExprListFuel_reads _ _ shareRest rfl sharing
  split at read
  · cases read
  rename_i refCount
  have refRest := (parseTagN0Small_reads sharingRest rfl refCount).2.1
  split at read
  · cases read
  rename_i refs
  obtain ⟨_, _, refsRest, _⟩ := parseAddrWordsList_reads _ refRest rfl refs
  split at read
  · cases read
  rename_i count
  have bound := (parseTagN0Small_reads refsRest rfl count).1
  split at read
  · cases read
  rename_i us
  have len := parsedLength rfl us
  repeat' split at read
  all_goals cases read <;> exact len.symm ▸ bound

theorem lookup_eq {s : ByteList} {pc : ParsedWConst} {c : Ixon.Constant}
    (bytes : ByteListOk s) (read : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c) (i : Nat) :
    idxLevelLookup (buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs)) i =
      (c.univs[i]?).map (convUniv id) := by
  have bound := tableLength_lt bytes read
  rw [← projected] at bound
  simp only [ofIxonConstant, List.length_map, Array.length_toList] at bound
  simp only [ofIxonConstant, map_levels]
  rw [lookup_tree (by simpa only [List.length_map, Array.length_toList] using Nat.le_of_lt bound),
    List.getElem?_map, Array.getElem?_toList]

theorem lookup {s : ByteList} {pc : ParsedWConst} {c : Ixon.Constant} {i : UInt64} {u : Level}
    (bytes : ByteListOk s) (read : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c)
    (level : (c.univs[i.toNat]?).map (convUniv id) = some u) :
    idxLevelLookup (buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs)) i.toNat = some u :=
  (lookup_eq bytes read projected i.toNat).trans level

/-- Resolution agrees for every list of indices, including lists with a
missing entry. Universe arguments retain the caller's order. -/
theorem resolve_eq {s : ByteList} {pc : ParsedWConst} {c : Ixon.Constant}
    (bytes : ByteListOk s) (read : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c) (us : List UInt64) :
    resolveUnivIdxsTree (buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs))
      (natListOfUInt64List us) =
      us.mapM (fun i => (c.univs[i.toNat]?).map (convUniv id)) := by
  induction us with
  | nil => rfl
  | cons i us ih =>
    rw [natListOfUInt64List, resolveUnivIdxsTree, lookup_eq bytes read projected, ih, List.mapM_cons]
    cases (c.univs[i.toNat]?).map (convUniv id) <;>
      cases us.mapM (fun i => (c.univs[i.toNat]?).map (convUniv id)) <;> rfl

theorem resolve {s : ByteList} {pc : ParsedWConst} {c : Ixon.Constant}
    {us : Array UInt64} {ls : List Level}
    (bytes : ByteListOk s) (read : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c)
    (levels : us.toList.mapM (fun i => (c.univs[i.toNat]?).map (convUniv id)) = some ls) :
    resolveUnivIdxsTree (buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs))
      (natListOfUInt64Array us) = some ls :=
  (resolve_eq bytes read projected us.toList).trans levels

end IxCCAiur.IxVM.LevelReading

#guard_kernel_axioms IxCCAiur.IxVM.LevelReading.lookup
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.LevelReading.resolve
  [propext, Classical.choice, Quot.sound]
