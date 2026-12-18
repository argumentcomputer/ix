module

public import IxCK.Kernel.Verify.BlockFastClasses
public import IxCK.Kernel.Checker.BlockFastParts

public section

/-!
# The block-shape recogniser's first-order copy equals the recogniser

`blockParts?FO_eq`: `blockParts?FO nPd block` (`IxCK/Kernel/Checker/BlockFastParts.lean`) is
`blockParts? nPd block`.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

theorem beq_false_not (b : Bool) : (b == false) = !b := by cases b <;> rfl

theorem recTargetOfFO_eq (names : List (Key md)) (mI : Nat) (ty : Expr md) :
    recTargetOfFO names mI ty = recTargetOf names mI ty := by
  unfold recTargetOfFO recTargetOf
  rw [stripPisFO_eq]
  rcases ty.stripPis mI with _ | ⟨bs, e⟩
  · rfl
  cases e <;> try rfl
  dsimp only
  rename_i dom _ _
  cases dom.getAppFn <;> try rfl
  dsimp only
  rw [keyIndexOfFO_eq]
  rcases List.findIdx? _ names with _ | _ <;> rfl

theorem recSumsOfMemberFO_eq (names : List (Key md)) (m : Nat) :
    ∀ rs : List (ConstantVal md × Nat × Nat × List (RecRule md)),
      recSumsOfMemberFO names m rs =
        (rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map fun q => (q.2.1, q.2.2.1)
  | [] => rfl
  | q :: rest => by
    rw [recSumsOfMemberFO, List.find?_cons, recTargetOfFO_eq]
    cases recTargetOf names q.2.1 q.1.type == m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact recSumsOfMemberFO_eq names m rest
    · rfl

theorem blockCountsFO_eq (nPd k nC nR : Nat) (cvT : ConstantVal md) (r : Option (Nat × Nat)) :
    blockCountsFO nPd k nC nR cvT r = blockCounts? nPd k nC nR cvT r := by
  unfold blockCountsFO blockCounts?
  rcases cvT.type.piBinders with ⟨bs, e⟩
  cases e <;> rcases r with _ | ⟨mI, rP⟩ <;> rfl

theorem blockMemberCountsFO_eq (nPd k nC : Nat) (names : List (Key md))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) :
    ∀ (m : Nat) (ts : List (ConstantVal md)),
      blockMemberCountsFO nPd k nC names rs m ts = blockMemberCounts? nPd k nC names rs m ts
  | _, [] => rfl
  | m, cvT :: ts => by
    rw [blockMemberCountsFO, blockMemberCounts?, recSumsOfMemberFO_eq, blockCountsFO_eq,
      blockMemberCountsFO_eq nPd k nC names rs (m + 1) ts]
    rcases blockCounts? nPd k nC rs.length cvT _ with _ | c
    · rfl
    rcases blockMemberCounts? nPd k nC names rs (m + 1) ts with _ | _ <;> rfl

theorem memberIdxAtFO_eq (names : List (Key md)) (lvls : List Level) (e : Expr md) :
    memberIdxAtFO names lvls e = memberIdxAt? names lvls e := by
  cases e <;> try rfl
  simp only [memberIdxAtFO, memberIdxAt?, levelListEqFO_eq, keyIndexOfFO_eq]
  split
  · rcases List.findIdx? _ names with _ | _ <;> rfl
  · rfl

theorem ctorMemberFO_eq (names : List (Key md)) (lps : List LevelParam) (nP : Nat)
    (c : ConstantVal md × Nat) :
    ctorMemberFO names (levelParamsToLevels lps) nP c = ctorMember? names lps nP c := by
  unfold ctorMemberFO ctorMember?
  rw [stripPisFO_eq, levelParamsToLevels_eq]
  rcases c.1.type.stripPis (nP + c.2) with _ | ⟨_, _⟩
  · rfl
  exact memberIdxAtFO_eq _ _ _

theorem ctorsOfMemberFO_eq (names : List (Key md)) (lps : List LevelParam) (nP m : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      ctorsOfMemberFO names (levelParamsToLevels lps) nP m cs =
        cs.filter fun c => ctorMember? names lps nP c == some m
  | [] => rfl
  | c :: rest => by
    rw [ctorsOfMemberFO, List.filter_cons, ctorMemberFO_eq,
      ctorsOfMemberFO_eq names lps nP m rest]
    rcases ctorMember? names lps nP c with _ | i
    · rfl
    by_cases h : i = m
    · subst h; simp
    · simp [h]

theorem blockGroupsFromFO_eq (names : List (Key md)) (lps : List LevelParam) (nP : Nat)
    (cs : List (ConstantVal md × Nat)) : ∀ (m n : Nat),
    blockGroupsFromFO names (levelParamsToLevels lps) nP cs m n =
      (List.range' m n).map fun m => cs.filter fun c => ctorMember? names lps nP c == some m
  | _, 0 => rfl
  | m, n + 1 => by
    rw [blockGroupsFromFO, List.range'_succ, List.map_cons, ctorsOfMemberFO_eq,
      blockGroupsFromFO_eq names lps nP cs (m + 1) n]

theorem blockGroupsFO_eq (names : List (Key md)) (lps : List LevelParam) (nP k : Nat)
    (cs : List (ConstantVal md × Nat)) :
    blockGroupsFO names lps nP k cs = blockGroups names lps nP k cs := by
  unfold blockGroupsFO blockGroups
  rw [blockGroupsFromFO_eq, List.range_eq_range']

theorem cvalNamesFO_eq : ∀ cs : List (ConstantVal md), cvalNamesFO cs = cs.map (·.name)
  | [] => rfl
  | c :: rest => by rw [cvalNamesFO, cvalNamesFO_eq rest, List.map_cons]

theorem formersUnreservedFO_eq : ∀ cs : List (ConstantVal md),
    formersUnreservedFO cs = cs.all fun c => reservedBasisNames.contains c.name == false
  | [] => rfl
  | c :: rest => by
    rw [formersUnreservedFO, formersUnreservedFO_eq rest, List.all_cons, keyListContainsFO_eq,
      beq_false_not]

theorem recsUnreservedFO_eq : ∀ rs : List (ConstantVal md × Nat × Nat × List (RecRule md)),
    recsUnreservedFO rs = rs.all fun r => reservedBasisNames.contains r.1.name == false
  | [] => rfl
  | r :: rest => by
    rw [recsUnreservedFO, recsUnreservedFO_eq rest, List.all_cons, keyListContainsFO_eq,
      beq_false_not]

theorem formersLpsFO_eq (lps : List LevelParam) : ∀ cs : List (ConstantVal md),
    formersLpsFO lps cs = cs.all fun c => c.levelParams == lps
  | [] => rfl
  | c :: rest => by rw [formersLpsFO, formersLpsFO_eq lps rest, List.all_cons, natListEqFO_eq]

theorem allShapeCtorsOk_eq (nP : Nat) (lps : List LevelParam) :
    ∀ cs : List (ConstantVal md × Nat × Nat),
      allShapeCtorsOk nP lps cs = cs.all (fun c => c.2.1 == nP && c.1.levelParams == lps &&
        reservedBasisNames.contains c.1.name == false)
  | [] => rfl
  | c :: rest => by
    rw [allShapeCtorsOk, allShapeCtorsOk_eq nP lps rest, List.all_cons, natListEqFO_eq,
      keyListContainsFO_eq, beq_false_not, natBeq_eq_beq]

theorem mapShapeCtors_eq : ∀ cs : List (ConstantVal md × Nat × Nat),
    mapShapeCtors cs = cs.map fun (c : (ConstantVal md) × Nat × Nat) => (c.1, c.2.2)
  | [] => rfl
  | c :: rest => by rw [mapShapeCtors, mapShapeCtors_eq rest, List.map_cons]

theorem blockMembersFO_eq : ∀ (cvTs : List (ConstantVal md)) (ns : List Nat)
    (gs : List (List (ConstantVal md × Nat))),
    blockMembersFO cvTs ns gs = ((cvTs.zip ns).zip gs).map
      fun (a : ((ConstantVal md) × Nat) × List ((ConstantVal md) × Nat)) =>
        (⟨a.1.1, a.1.2, a.2⟩ : MemberShape md)
  | cvT :: ts, n :: ns, g :: gs => by
    rw [blockMembersFO, blockMembersFO_eq ts ns gs, List.zip_cons_cons, List.zip_cons_cons,
      List.map_cons]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

theorem blockRecShapesFO_eq (names : List (Key md)) :
    ∀ rs : List (ConstantVal md × Nat × Nat × List (RecRule md)),
      blockRecShapesFO names rs = rs.map
        fun (r : (ConstantVal md) × Nat × Nat × List (RecRule md)) =>
          (⟨r.1, r.2.2.1, r.2.1, recTargetOf names r.2.1 r.1.type,
            r.2.2.2.map RecRule.rhs⟩ : RecShape md)
  | [] => rfl
  | r :: rest => by
    rw [blockRecShapesFO, blockRecShapesFO_eq names rest, List.map_cons, recTargetOfFO_eq,
      ruleRhssFO_eq]

theorem blockShape?FO_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    blockShape?FO nPd block = blockShape? nPd block := by
  unfold blockShape?FO blockShape?
  rw [blockSplitFO_eq]
  rcases blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rfl
  dsimp only
  rcases cvTs with _ | ⟨cvT0, cvTs⟩
  · rfl
  rcases rs with _ | ⟨⟨cvR0, mI0, rP0, rules0⟩, rs⟩
  · rfl
  dsimp only
  simp only [cvalNamesFO_eq, blockMemberCountsFO_eq]
  rcases blockMemberCounts? nPd _ cs.length _ _ 0 _ with _ | nIdxs
  · rfl
  dsimp only
  simp only [formersUnreservedFO_eq, recsUnreservedFO_eq, formersLpsFO_eq, allShapeCtorsOk_eq,
    stripPisFO_eq, levelIsZeroFO_eq, ← Level.isEquiv_zero_beq_true, blockGroupsFO_eq,
    mapShapeCtors_eq, blockMembersFO_eq, blockRecShapesFO_eq, natListEqFO_eq,
    natListContainsFO_eq]
  split
  · rcases Expr.stripPis (nPd + nIdxs.headD 0) cvT0.type with _ | ⟨_, e⟩
    all_goals try cases e
    all_goals
      rcases cvR0.levelParams with _ | ⟨elim, relps⟩
      · rfl
      dsimp only
      split
      all_goals first | (simp only; done) | simp only [↓reduceIte]
  · rfl

theorem blockParts?FO_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    blockParts?FO nPd block = blockParts? nPd block := by
  unfold blockParts?FO blockParts?
  rw [blockShape?FO_eq]
  rcases blockShape? nPd block with _ | _ <;> rfl

end Ix.Kernel.BlockFast
