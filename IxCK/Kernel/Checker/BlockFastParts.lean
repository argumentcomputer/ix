module

public import IxCK.Kernel.Checker.BlockFastClasses

@[expose] public section

/-!
# First-order uniform installer: the block's shape

`blockParts?FO` is `blockParts?` (`IxCK/Kernel/Inductives/BlockParts.lean`), the recogniser that
reads a block's `BlockParts` off its stored constants, with every list combinator over a closure
written as a named recursion and the equality tests first-order.
-/

namespace Ix.Kernel

variable {md : Mode}

/-- First-order `recTargetOf`. -/
def recTargetOfFO (names : List (Key md)) (mI : Nat) (ty : Expr md) : Nat :=
  match stripPisFO mI ty with
  | none => names.length
  | some q =>
    match q.2 with
    | .forallE dom _ _ =>
      match dom.getAppFn with
      | .const n _ =>
        match keyIndexOfFO n names 0 with
        | some i => i
        | none => names.length
      | .bvar _ | .fvar _ _ | .sort _ | .app _ _ | .lam _ _ _ | .forallE _ _ _
      | .letE _ _ _ _ | .lit _ | .proj _ _ _ => names.length
    | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
    | .letE _ _ _ _ | .lit _ | .proj _ _ _ => names.length

/-- First-order `(rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map fun q => (q.2.1, q.2.2.1)`. -/
def recSumsOfMemberFO (names : List (Key md)) (m : Nat) :
    List (ConstantVal md × Nat × Nat × List (RecRule md)) → Option (Nat × Nat)
  | [] => none
  | q :: rest =>
    if recTargetOfFO names q.2.1 q.1.type == m then some (q.2.1, q.2.2.1)
    else recSumsOfMemberFO names m rest

/-- `blockCounts?` at a former whose telescope does not end in a sort. -/
def blockCountsDefFO (nPd k nC nR : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | none => none
  | some (mI, rP) =>
    if rP < nC + k || mI < rP then none
    else if rP - (nC + k) == nPd then some (nPd, mI - rP)
    else if k < nR && nPd + nR + nC ≤ rP then some (nPd, mI - rP)
    else none

/-- First-order `blockCounts?`. -/
def blockCountsFO (nPd k nC nR : Nat) (cvT : ConstantVal md) (r : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  let pb := cvT.type.piBinders
  match pb.2 with
  | .sort _ => if nPd ≤ pb.1.length then some (nPd, pb.1.length - nPd) else none
  | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => blockCountsDefFO nPd k nC nR r

/-- First-order `blockMemberCounts?`. -/
def blockMemberCountsFO (nPd k nC : Nat) (names : List (Key md))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) :
    Nat → List (ConstantVal md) → Option (List Nat)
  | _, [] => some []
  | m, cvT :: ts =>
    match blockCountsFO nPd k nC rs.length cvT (recSumsOfMemberFO names m rs) with
    | none => none
    | some c =>
      match blockMemberCountsFO nPd k nC names rs (m + 1) ts with
      | none => none
      | some ns => some (c.2 :: ns)

/-- First-order `memberIdxAt?`. -/
def memberIdxAtFO (names : List (Key md)) (lvls : List Level) : Expr md → Option Nat
  | .const n us => if levelListEqFO us lvls then keyIndexOfFO n names 0 else none
  | .bvar _ | .fvar _ _ | .sort _ | .app _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => none

/-- First-order `ctorMember?`, `lvls` being the block's level parameters as levels. -/
def ctorMemberFO (names : List (Key md)) (lvls : List Level) (nP : Nat)
    (c : ConstantVal md × Nat) : Option Nat :=
  match stripPisFO (nP + c.2) c.1.type with
  | some q => memberIdxAtFO names lvls q.2.getAppFn
  | none => none

/-- First-order `cs.filter fun c => ctorMember? names lps nP c == some m`. -/
def ctorsOfMemberFO (names : List (Key md)) (lvls : List Level) (nP m : Nat) :
    List (ConstantVal md × Nat) → List (ConstantVal md × Nat)
  | [] => []
  | c :: rest =>
    match ctorMemberFO names lvls nP c with
    | some i =>
      if i == m then c :: ctorsOfMemberFO names lvls nP m rest
      else ctorsOfMemberFO names lvls nP m rest
    | none => ctorsOfMemberFO names lvls nP m rest

/-- First-order `(List.range' m n).map fun m => ctorsOfMemberFO names lvls nP m cs`. -/
def blockGroupsFromFO (names : List (Key md)) (lvls : List Level) (nP : Nat)
    (cs : List (ConstantVal md × Nat)) : Nat → Nat → List (List (ConstantVal md × Nat))
  | _, 0 => []
  | m, n + 1 => ctorsOfMemberFO names lvls nP m cs :: blockGroupsFromFO names lvls nP cs (m + 1) n

/-- First-order `blockGroups`. -/
def blockGroupsFO (names : List (Key md)) (lps : List LevelParam) (nP k : Nat)
    (cs : List (ConstantVal md × Nat)) : List (List (ConstantVal md × Nat)) :=
  if k == 1 then [cs] else blockGroupsFromFO names (levelParamsToLevels lps) nP cs 0 k

/-- First-order `cvTs.map (·.name)`. -/
def cvalNamesFO : List (ConstantVal md) → List (Key md)
  | [] => []
  | c :: rest => c.name :: cvalNamesFO rest

/-- First-order `cvTs.all fun c => reservedBasisNames.contains c.name == false`. -/
def formersUnreservedFO : List (ConstantVal md) → Bool
  | [] => true
  | c :: rest => !keyListContainsFO reservedBasisNames c.name && formersUnreservedFO rest

/-- First-order `rs.all fun r => reservedBasisNames.contains r.1.name == false`. -/
def recsUnreservedFO : List (ConstantVal md × Nat × Nat × List (RecRule md)) → Bool
  | [] => true
  | r :: rest => !keyListContainsFO reservedBasisNames r.1.name && recsUnreservedFO rest

/-- First-order `cvTs.all fun c => c.levelParams == lps`. -/
def formersLpsFO (lps : List LevelParam) : List (ConstantVal md) → Bool
  | [] => true
  | c :: rest => natListEqFO c.levelParams lps && formersLpsFO lps rest

/-- First-order `((cvTs.zip nIdxs).zip groups).map fun a => ⟨a.1.1, a.1.2, a.2⟩`. -/
def blockMembersFO : List (ConstantVal md) → List Nat → List (List (ConstantVal md × Nat)) →
    List (MemberShape md)
  | cvT :: ts, n :: ns, g :: gs => ⟨cvT, n, g⟩ :: blockMembersFO ts ns gs
  | [], _, _ => []
  | _ :: _, [], _ => []
  | _ :: _, _ :: _, [] => []

/-- First-order `rs.map fun r => ⟨r.1, r.2.2.1, r.2.1, recTargetOf names r.2.1 r.1.type, r.2.2.2.map (·.rhs)⟩`. -/
def blockRecShapesFO (names : List (Key md)) :
    List (ConstantVal md × Nat × Nat × List (RecRule md)) → List (RecShape md)
  | [] => []
  | r :: rest =>
    ⟨r.1, r.2.2.1, r.2.1, recTargetOfFO names r.2.1 r.1.type, ruleRhssFO r.2.2.2⟩ ::
      blockRecShapesFO names rest

/-- First-order `blockShape?`. -/
def blockShape?FO (nPd : Nat) (block : List (ConstantInfo md)) : Option (BlockShape md) :=
  match blockSplitFO block with
  | none => none
  | some (cvTs, cs, rs) =>
    match cvTs with
    | [] => none
    | cvT0 :: _ =>
      match rs with
      | [] => none
      | (cvR0, _, _, _) :: _ =>
        let lps := cvT0.levelParams
        let names := cvalNamesFO cvTs
        let k := cvTs.length
        match blockMemberCountsFO nPd k cs.length names rs 0 cvTs with
        | none => none
        | some nIdxs =>
          let nP := nPd
          if formersUnreservedFO cvTs && recsUnreservedFO rs && formersLpsFO lps cvTs &&
              allShapeCtorsOk nP lps cs then
            let s : Level :=
              match stripPisFO (nP + nIdxs.headD 0) cvT0.type with
              | none => .zero
              | some q =>
                match q.2 with
                | .sort s => s
                | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _ _
                | .forallE _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ => .zero
            let isProp := levelIsZeroFO s
            let groups := blockGroupsFO names lps nP k (mapShapeCtors cs)
            let members := blockMembersFO cvTs nIdxs groups
            let recsL := blockRecShapesFO names rs
            match cvR0.levelParams with
            | elim :: relps =>
              if natListEqFO relps lps && !natListContainsFO lps elim then
                some ⟨members, recsL, nP, elim, s, true, isProp, []⟩
              else some ⟨members, recsL, nP, 0, s, false, isProp, []⟩
            | [] => some ⟨members, recsL, nP, 0, s, false, isProp, []⟩
          else none

/-- First-order `blockParts?`. -/
def blockParts?FO (nPd : Nat) (block : List (ConstantInfo md)) : Option (BlockParts md) :=
  match blockShape?FO nPd block with
  | some p => some ⟨p⟩
  | none => none

end Ix.Kernel
