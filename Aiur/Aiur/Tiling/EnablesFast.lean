import Aiur.Tiling.Enables
import Aiur.Tiling.Ixa

/-!
# A faster `checkEnables`, proved equal

`boolDirect cs e` compares the normal form of every constraint of `cs` with
two polynomials built from `e`, and `checkEnables` asks it for every enable,
every variable near an enable and every one-hot candidate: the constraints'
normal forms are recomputed on every query. The `…N` functions below take the
normal forms `norms cs` computed once per chip and are otherwise the same
definitions; `checkEnables_eq` and `IChip.checkEnables_eq` are `@[csimp]`, so
compiled code runs `checkEnablesN` wherever `checkEnables` is called, with no
change to any statement.
-/

namespace Aiur.Tiling.Bridge

open Aiur.Circuit
open Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]

/-- The normal form of every constraint. -/
def norms (cs : List (ArithExpr F)) : List (Poly F) := cs.map fun c => Poly.norm (Poly.ofExpr c)

def boolDirectN (ns : List (Poly F)) (e : ArithExpr F) : Bool :=
  Poly.Identical (Poly.ofExpr e) ([] : Poly F) || Poly.Identical (Poly.ofExpr e) (Poly.const 1) ||
    let a := Poly.norm (Poly.ofExpr (boolExpr e))
    let b := Poly.norm (Poly.ofExpr (.sub e (.mul e e)))
    ns.any fun n => n == a || n == b

theorem boolDirectN_eq (cs : List (ArithExpr F)) (e : ArithExpr F) :
    boolDirectN (norms cs) e = boolDirect cs e := by
  simp [boolDirectN, boolDirect, norms, Poly.Identical, List.any_map, Function.comp_def]

def boolCertN (ns : List (Poly F)) : ArithExpr F → Bool
  | .mul x y => boolDirectN ns (.mul x y) || (boolCertN ns x && boolCertN ns y)
  | .sub x y => boolDirectN ns (.sub x y) ||
      (Poly.Identical (Poly.ofExpr x) (Poly.const 1) && boolCertN ns y)
  | e => boolDirectN ns e

theorem boolCertN_eq (cs : List (ArithExpr F)) : ∀ e, boolCertN (norms cs) e = boolCert cs e
  | .mul x y => by simp only [boolCertN, boolCert, boolDirectN_eq, boolCertN_eq cs x, boolCertN_eq cs y]
  | .sub x y => by simp only [boolCertN, boolCert, boolDirectN_eq, boolCertN_eq cs y]
  | .const _ => by simp only [boolCertN, boolCert, boolDirectN_eq]
  | .var _ => by simp only [boolCertN, boolCert, boolDirectN_eq]
  | .add _ _ => by simp only [boolCertN, boolCert, boolDirectN_eq]

def boolSumN (cs : List (ArithExpr F)) (ns : List (Poly F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  match addVars e with
  | none => false
  | some I => decide I.Nodup && cs.any fun c =>
      let J := (varsOf c).dedup
      I.all (· ∈ J) && J.all (fun j => boolDirectN ns (.var j)) && boolDirectN ns (sumExpr J) &&
        decide (J.length < bound)

theorem boolSumN_eq (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) :
    boolSumN cs (norms cs) bound e = boolSum cs bound e := by
  unfold boolSumN boolSum
  simp only [boolDirectN_eq]
  rfl

def boolLinearN (cs : List (ArithExpr F)) (ns : List (Poly F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  let I := (varsOf e).dedup
  !I.isEmpty && boolSumN cs ns bound (addOf I) &&
    (Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (addOf I)) ||
      Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (.sub (.const 1) (addOf I))))

theorem boolLinearN_eq (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) :
    boolLinearN cs (norms cs) bound e = boolLinear cs bound e := by
  simp only [boolLinearN, boolLinear, boolSumN_eq]

def boolVarsN (cs : List (ArithExpr F)) (ns : List (Poly F)) (e : ArithExpr F) : List Var :=
  let E := (varsOf e).dedup
  let near := cs.filter fun c => (varsOf c).any (· ∈ E)
  (E ++ near.flatMap varsOf).dedup.filter fun v => boolDirectN ns (.var v)

theorem boolVarsN_eq (cs : List (ArithExpr F)) (e : ArithExpr F) :
    boolVarsN cs (norms cs) e = boolVars cs e := by
  simp only [boolVarsN, boolVars, boolDirectN_eq]

def boolEnumN (cs : List (ArithExpr F)) (ns : List (Poly F)) (e : ArithExpr F) : Bool :=
  let V := boolVarsN cs ns e
  let C := cs.filter fun c => (varsOf c).all (· ∈ V)
  decide (V.length ≤ 12) && (varsOf e).all (· ∈ V) &&
    V.sublists.all fun S =>
      !(C.all fun c => decide (c.denote (indicator S) = 0)) ||
        decide (e.denote (indicator S) = 0) || decide (e.denote (indicator S) = 1)

theorem boolEnumN_eq (cs : List (ArithExpr F)) (e : ArithExpr F) :
    boolEnumN cs (norms cs) e = boolEnum cs e := by
  simp only [boolEnumN, boolEnum, boolVarsN_eq]

def boolEnumOnN (cs : List (ArithExpr F)) (ns : List (Poly F)) (V0 : List Var)
    (e : ArithExpr F) : Bool :=
  let V := V0.dedup.filter fun v => boolDirectN ns (.var v)
  let C := cs.filter fun c => (varsOf c).all (· ∈ V)
  decide (V.length ≤ 12) && (varsOf e).all (· ∈ V) &&
    V.sublists.all fun S =>
      !(C.all fun c => decide (c.denote (indicator S) = 0)) ||
        decide (e.denote (indicator S) = 0) || decide (e.denote (indicator S) = 1)

theorem boolEnumOnN_eq (cs : List (ArithExpr F)) (V0 : List Var) (e : ArithExpr F) :
    boolEnumOnN cs (norms cs) V0 e = boolEnumOn cs V0 e := by
  simp only [boolEnumOnN, boolEnumOn, boolDirectN_eq]

def boolEnumNearN (cs : List (ArithExpr F)) (ns : List (Poly F)) (e : ArithExpr F) : Bool :=
  let E := (varsOf e).dedup
  boolEnumOnN cs ns E e || (boolOneOut cs E).any fun v => boolEnumOnN cs ns (E ++ [v]) e

theorem boolEnumNearN_eq (cs : List (ArithExpr F)) (e : ArithExpr F) :
    boolEnumNearN cs (norms cs) e = boolEnumNear cs e := by
  simp only [boolEnumNearN, boolEnumNear, boolEnumOnN_eq]

def hierGroupN (ns : List (Poly F)) (bound : Nat) (T : List Var) : Bool :=
  decide T.Nodup && decide (T.length < bound) && T.all (fun j => boolDirectN ns (.var j)) &&
    boolDirectN ns (sumExpr T)

theorem hierGroupN_eq (cs : List (ArithExpr F)) (bound : Nat) (T : List Var) :
    hierGroupN (norms cs) bound T = hierGroup cs bound T := by
  simp only [hierGroupN, hierGroup, boolDirectN_eq]

def hierRefineN (ns : List (Poly F)) (bound : Nat) (I S : List Var) (x y : ArithExpr F) :
    Option (List Var) :=
  match addVars x with
  | none => none
  | some T =>
    let U := (varsOf y).dedup.filter (· ∉ T)
    if (hierUseful I S T U && U.all (· ∈ S) &&
        Poly.Identical (Poly.ofExpr y) (Poly.ofExpr (.sub (sumExpr U) (sumExpr T))) &&
        hierGroupN ns bound T) = true then
      some (S.filter (· ∉ U) ++ T)
    else none

theorem hierRefineN_eq (cs : List (ArithExpr F)) (bound : Nat) (I S : List Var)
    (x y : ArithExpr F) :
    hierRefineN (norms cs) bound I S x y = hierRefine cs bound I S x y := by
  simp only [hierRefineN, hierRefine, hierGroupN_eq] <;> rfl

def hierAtN (ns : List (Poly F)) (bound : Nat) (I S : List Var) :
    ArithExpr F → Option (List Var)
  | .mul x y =>
    match hierRefineN ns bound I S x y with
    | some S' => some S'
    | none => hierRefineN ns bound I S y x
  | _ => none

theorem hierAtN_eq (cs : List (ArithExpr F)) (bound : Nat) (I S : List Var) :
    ∀ c, hierAtN (norms cs) bound I S c = hierAt cs bound I S c
  | .mul x y => by simp only [hierAtN, hierAt, hierRefineN_eq] <;> rfl
  | .const _ => rfl
  | .var _ => rfl
  | .add _ _ => rfl
  | .sub _ _ => rfl

def hierStepN (ns : List (Poly F)) (bound : Nat) (I S : List Var) :
    List (ArithExpr F) → Option (List Var)
  | [] => none
  | c :: ds =>
    match hierAtN ns bound I S c with
    | some S' => some S'
    | none => hierStepN ns bound I S ds

theorem hierStepN_eq (cs : List (ArithExpr F)) (bound : Nat) (I S : List Var) :
    ∀ ds, hierStepN (norms cs) bound I S ds = hierStep cs bound I S ds
  | [] => rfl
  | c :: ds => by simp only [hierStepN, hierStep, hierAtN_eq, hierStepN_eq cs bound I S ds] <;> rfl

def hierSatN (cs : List (ArithExpr F)) (ns : List (Poly F)) (bound : Nat) (I : List Var) :
    Nat → List Var → List Var
  | 0, S => S
  | fuel + 1, S =>
    if (I.all (· ∈ S)) = true then S
    else
      match hierStepN ns bound I S cs with
      | some S' => hierSatN cs ns bound I fuel S'
      | none => S

theorem hierSatN_eq (cs : List (ArithExpr F)) (bound : Nat) (I : List Var) :
    ∀ fuel S, hierSatN cs (norms cs) bound I fuel S = hierSat cs bound I fuel S
  | 0, _ => rfl
  | fuel + 1, S => by
    simp only [hierSatN, hierSat, hierStepN_eq, hierSatN_eq cs bound I fuel] <;> rfl

def hierSplitAtN (ns : List (Poly F)) (bound : Nat) (S : List Var) (e : ArithExpr F) :
    ArithExpr F → Bool
  | .mul x y =>
    match addVars x with
    | none => false
    | some T =>
      let U := (varsOf y).dedup.filter (· ∉ T)
      let d : ArithExpr F := .sub (sumExpr U) (sumExpr T)
      U.all (· ∈ S) &&
        (Poly.Identical (Poly.ofExpr e) (Poly.ofExpr d) ||
          Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (.sub (.const 1) d))) &&
        Poly.Identical (Poly.ofExpr y) (Poly.ofExpr d) && hierGroupN ns bound T
  | _ => false

theorem hierSplitAtN_eq (cs : List (ArithExpr F)) (bound : Nat) (S : List Var)
    (e : ArithExpr F) : ∀ c, hierSplitAtN (norms cs) bound S e c = hierSplitAt cs bound S e c
  | .mul x y => by simp only [hierSplitAtN, hierSplitAt, hierGroupN_eq] <;> rfl
  | .const _ => rfl
  | .var _ => rfl
  | .add _ _ => rfl
  | .sub _ _ => rfl

def hierCoverN (cs : List (ArithExpr F)) (ns : List (Poly F)) (bound : Nat) (I S : List Var)
    (shape : Bool) (e : ArithExpr F) : Bool :=
  (shape && I.all fun v => v ∈ S) || cs.any (hierSplitAtN ns bound S e)

theorem hierCoverN_eq (cs : List (ArithExpr F)) (bound : Nat) (I S : List Var) (shape : Bool)
    (e : ArithExpr F) : hierCoverN cs (norms cs) bound I S shape e = hierCover cs bound I S shape e := by
  have split : hierSplitAtN (norms cs) bound S e = hierSplitAt cs bound S e :=
    funext (hierSplitAtN_eq cs bound S e)
  simp only [hierCoverN, hierCover, split]

def boolHierOnN (cs : List (ArithExpr F)) (ns : List (Poly F)) (bound : Nat) (e : ArithExpr F) :
    Bool :=
  let I := (varsOf e).dedup
  let shape := Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (sumExpr I)) ||
    Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (.sub (.const 1) (sumExpr I)))
  !I.isEmpty &&
    cs.any fun c =>
      let J := (varsOf c).dedup
      hierGroupN ns bound J && hierCoverN cs ns bound I (hierSatN cs ns bound I cs.length J) shape e

theorem boolHierOnN_eq (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) :
    boolHierOnN cs (norms cs) bound e = boolHierOn cs bound e := by
  simp only [boolHierOnN, boolHierOn, hierGroupN_eq, hierSatN_eq, hierCoverN_eq]

def hierZeroAtN (ns : List (Poly F)) (bound : Nat) (E : List Var) : ArithExpr F → List Var
  | .mul x y =>
    match addVars x with
    | none => []
    | some T =>
      if (T.any (· ∈ E) &&
          Poly.Identical (Poly.ofExpr y) (Poly.ofExpr (.sub (.const 0) (sumExpr T))) &&
          hierGroupN ns bound T) = true then T
      else []
  | _ => []

theorem hierZeroAtN_eq (cs : List (ArithExpr F)) (bound : Nat) (E : List Var) :
    ∀ c, hierZeroAtN (norms cs) bound E c = hierZeroAt cs bound E c
  | .mul x y => by simp only [hierZeroAtN, hierZeroAt, hierGroupN_eq] <;> rfl
  | .const _ => rfl
  | .var _ => rfl
  | .add _ _ => rfl
  | .sub _ _ => rfl

def boolHierN (cs : List (ArithExpr F)) (ns : List (Poly F)) (bound : Nat) (e : ArithExpr F) :
    Bool :=
  let E := (varsOf e).dedup
  boolHierOnN cs ns bound (zeroSubst (cs.flatMap (hierZeroAtN ns bound E)) e)

theorem boolHierN_eq (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) :
    boolHierN cs (norms cs) bound e = boolHier cs bound e := by
  have zeros : (hierZeroAtN (norms cs) bound (varsOf e).dedup) =
      hierZeroAt cs bound (varsOf e).dedup := funext (hierZeroAtN_eq cs bound _)
  simp only [boolHierN, boolHier, boolHierOnN_eq, zeros]

def boolEnumOnUpToN (cs : List (ArithExpr F)) (ns : List (Poly F)) (lim : Nat) (V0 : List Var)
    (e : ArithExpr F) : Bool :=
  let V := V0.dedup.filter fun v => boolDirectN ns (.var v)
  let C := cs.filter fun c => (varsOf c).all (· ∈ V)
  decide (V.length ≤ lim) && (varsOf e).all (· ∈ V) &&
    V.sublists.all fun S =>
      !(C.all fun c => decide (c.denote (indicator S) = 0)) ||
        decide (e.denote (indicator S) = 0) || decide (e.denote (indicator S) = 1)

theorem boolEnumOnUpToN_eq (cs : List (ArithExpr F)) (lim : Nat) (V0 : List Var)
    (e : ArithExpr F) :
    boolEnumOnUpToN cs (norms cs) lim V0 e = boolEnumOnUpTo cs lim V0 e := by
  simp only [boolEnumOnUpToN, boolEnumOnUpTo, boolDirectN_eq]

def boolCloseVarsN (cs : List (ArithExpr F)) (ns : List (Poly F)) (minOut minVars : Nat)
    (e : ArithExpr F) : List Var :=
  let E := (varsOf e).dedup
  let near := cs.filter fun c =>
    (varsOf c).any (· ∈ E) && decide (minOut ≤ ((varsOf c).dedup.filter (· ∉ E)).length) &&
      decide (minVars ≤ (varsOf c).dedup.length) &&
      (varsOf c).all fun v => boolDirectN ns (.var v)
  E ++ ((near.flatMap varsOf).dedup.filter (· ∉ E))

theorem boolCloseVarsN_eq (cs : List (ArithExpr F)) (minOut minVars : Nat) (e : ArithExpr F) :
    boolCloseVarsN cs (norms cs) minOut minVars e = boolCloseVars cs minOut minVars e := by
  simp only [boolCloseVarsN, boolCloseVars, boolDirectN_eq]

def boolEnumCloseN (cs : List (ArithExpr F)) (ns : List (Poly F)) (e : ArithExpr F) : Bool :=
  boolEnumOnUpToN cs ns 18 (boolCloseVarsN cs ns 2 0 e) e ||
    boolEnumOnUpToN cs ns 18 (boolCloseVarsN cs ns 1 6 e) e

theorem boolEnumCloseN_eq (cs : List (ArithExpr F)) (e : ArithExpr F) :
    boolEnumCloseN cs (norms cs) e = boolEnumClose cs e := by
  simp only [boolEnumCloseN, boolEnumClose, boolEnumOnUpToN_eq, boolCloseVarsN_eq]

def boolAnyN (cs : List (ArithExpr F)) (ns : List (Poly F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  boolCertN ns e || boolSumN cs ns bound e || boolLinearN cs ns bound e || boolEnumN cs ns e ||
    boolEnumNearN cs ns e || boolHierN cs ns bound e || boolEnumCloseN cs ns e

theorem boolAnyN_eq (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) :
    boolAnyN cs (norms cs) bound e = boolAny cs bound e := by
  simp only [boolAnyN, boolAny, boolCertN_eq, boolSumN_eq, boolLinearN_eq, boolEnumN_eq,
    boolEnumNearN_eq, boolHierN_eq, boolEnumCloseN_eq]

def boolCertAtN (cs : List (ArithExpr F)) (ns : List (Poly F)) (bound : Nat) (sel : Var)
    (e : ArithExpr F) : Bool :=
  boolAnyN cs ns bound e ||
    (let split := Poly.norm (Poly.ofExpr (.mul (.sub (.const 1) (.var sel)) e))
     (ns.any fun n => n == split) && boolAnyN cs ns bound (substVar sel 1 e))

theorem boolCertAtN_eq (cs : List (ArithExpr F)) (bound : Nat) (sel : Var) (e : ArithExpr F) :
    boolCertAtN cs (norms cs) bound sel e = boolCertAt cs bound sel e := by
  simp only [boolCertAtN, boolCertAt, boolAnyN_eq]
  simp [norms, Poly.Identical, List.any_map, Function.comp_def]

def checkEnablesN (bound : Nat) (c : Chip F) : Bool :=
  let a := Activation.compile c
  let ns := norms a.constraints
  a.sends.all (fun s => boolCertAtN a.constraints ns bound c.numVars s.enable) &&
    a.memory.all (fun m => boolCertAtN a.constraints ns bound c.numVars m.enable)

@[csimp] theorem checkEnables_eq : @checkEnables = @checkEnablesN := by
  funext F _ _ bound c
  simp only [checkEnables, checkEnablesN, boolCertAtN_eq]

end Aiur.Tiling.Bridge

namespace Aiur.Tiling.Ixa

open Aiur.Tiling.Bridge

variable {F : Type} [Field F] [DecidableEq F]

def IChip.checkEnablesN (bound : Nat) (x : IChip F) : Bool :=
  let ns := norms x.constraints
  x.sends.all (fun s => boolCertAtN x.constraints ns bound x.activation s.enable) &&
    x.memory.all (fun m => boolCertAtN x.constraints ns bound x.activation m.enable)

@[csimp] theorem IChip.checkEnables_eq : @IChip.checkEnables = @IChip.checkEnablesN := by
  funext F _ _ bound x
  simp only [IChip.checkEnables, IChip.checkEnablesN, boolCertAtN_eq]

end Aiur.Tiling.Ixa
