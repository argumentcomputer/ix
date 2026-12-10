module

public import IxCK.Kernel.Checker.CoreFinal
public import IxCK.Kernel.Inductives.NativeInstall

@[expose] public section

/-!
# First-order concrete `SilentM` inductive checkers (`checkNativeFast` & `checkModeledFO`)

Provides concrete, 100% first-order `SilentM md` implementations of the direct
fixpoint inductive checker (`checkNative`) and the generic modeled inductive
checker (`checkModeledFast`), eliminating:
* `[Monad m]` / `[MonadExcept]` `bind`/`throw` closures;
* `CheckerOps md m` struct-field closures (`fastOpsSilent` / `fastOpsSilentConst`);
* `List.map` / `List.all` / `List.any` / `List.filter` / `List.foldlM` / `List.mapM` /
  `Option.bind` / `Option.map` closures touching `Expr` or `CoreFast`;
* `DecidableEq` / `BEq` / `List.beq` / `List.contains`, multi-scrutinee tuple
  matches, and multi-constructor wildcard join points.

Every call into `CoreFast` and `LevelFast` passes `fastCheckFuel` (`2^62 - 1`)
directly, so:
1. Compiled circuits keep `CoreFast`, `LevelFast`, `FinalTrie`, and `Expr` 100%
   unpoisoned by defunctionalized closure dispatchers (`_apply_1`/`_apply_2`);
2. Certified Fuel Erasure (`exact2Pow39 = true`) erases `fuel` cleanly across
   `TrieCheck`/`Indexed`/`CoreFast`/`LevelFast` without colliding with
   `normPosDomFast`'s bounded positivity-walk counter (`1024`).

Exact equality with `checkNative (fastOpsSilent fastCheckFuel false)` and
`checkModeledFast (fastOpsSilent fastCheckFuel false)` is proved in
`IxCK/Kernel/Verify/NativeFast.lean`.
-/

namespace Ix.Kernel

/-! ## First-order list and expression helpers -/

/-- First-order `lps.map Level.param`. -/
def levelParamsToLevels : List LevelParam → List Level := sorry

/-- First-order `es.map Expr.fvarTypeD`. -/
def mapFvarTypeD : List (Expr md) → List (Expr md) := sorry

/-- First-order `cs.map (·.1.name)`. -/
def mapCtorNames : List (ConstantVal md × Nat) → List (Key md) := sorry

/-- First-order `block.map (·.name)`. -/
def mapConstNames : List (ConstantInfo md) → List (Key md) := sorry

/-- First-order `block.filter isRecInfo`. -/
def filterRecs : List (ConstantInfo md) → List (ConstantInfo md) := sorry

/-- First-order `block.filter (!isRecInfo)`. -/
def filterNonRecs : List (ConstantInfo md) → List (ConstantInfo md) := sorry

/-- First-order `rest.all ConstantInfo.isRecInfo`. -/
def allIsRecInfo : List (ConstantInfo md) → Bool := sorry

/-- First-order twin of `recsFormSuffix`. -/
def recsFormSuffixFO : List (ConstantInfo md) → Bool := sorry

/-- First-order `List.zipWith (fun x b => (x.fvarTypeD, b.2))`. -/
def zipParamBinders (xs : List (Expr md)) (bs : List (Expr md × BinderMeta)) :
    List (Expr md × BinderMeta) := sorry

/-- First-order `es.map (Expr.liftLooseBVars amount cutoff)`. -/
def mapLiftLooseBVars (amount cutoff : Nat) : List (Expr md) → List (Expr md) := sorry

/-- First-order `es.map (Expr.lowerBVars amount cutoff)`. -/
def mapLowerBVars (amount cutoff : Nat) : List (Expr md) → List (Expr md) := sorry

/-- First-order `es.map (structIdxAt nF o i l m)`. -/
def mapStructIdxAt (nF o i l m : Nat) : List (Expr md) → List (Expr md) := sorry

/-- First-order descending `bvar` list `[.bvar (top - 1), ..., .bvar (top - n)]` (`acc`-threaded). -/
def mkBVarDescAcc (top : Nat) : Nat → List (Expr md) → List (Expr md) := sorry

/-- First-order `(List.range n).map (fun k => Expr.bvar (n - 1 - k))`. -/
@[inline] def mkBVarDesc (n : Nat) : List (Expr md) := sorry

/-- First-order `structUsedLater` (uses `stripPisFO` + guarded `hasLooseBVarFO`,
zero `Option.map`, zero `Std.HashMap`). -/
@[inline] def structUsedLaterFO (cty : Expr md) (nP j : Nat) : Bool := sorry

/-- First-order `structFieldTeleOf` (uses `stripPisFO`). -/
@[inline] def structFieldTeleOfFO (cty : Expr md) (nP nF i : Nat) : List (Expr md × BinderMeta) := sorry

/-- First-order `structFieldIdxOf` (uses `stripPisFO` and `getAppArgsFast`). -/
@[inline] def structFieldIdxOfFO (cty : Expr md) (nP nF i : Nat) : List (Expr md) := sorry

/-- First-order `Expr.ctorTeleOk` (uses `stripPisFO`, explicit 10-ctor dispatch). -/
@[inline] def ctorTeleOkFO (ty : Expr md) (k : Nat) : Bool := sorry

/-- First-order `Expr.instPisAtLift` (single-scrutinee `List` then `Expr`). -/
def instPisAtLiftFO : List (Expr md) → Expr md → Option (Expr md) := sorry

/-- First-order `openPisAtFvars` (single-scrutinee `Nat` then `Expr`). -/
def openPisAtFvarsFO : Nat → Expr md → Nat → Option (List (Expr md) × Expr md) := sorry

/-- First-order `isEqHead` (uses `keyEqFO`, explicit single-level matches). -/
@[inline] def isEqHeadFO : Expr md → Bool := sorry

/-- First-order `eqHeadLevel` (explicit single-level matches). -/
@[inline] def eqHeadLevelFO : Expr md → Level := sorry

/-- First-order `nativeCounts?` (single-level `Expr` match + `Nat.beq`). -/
def nativeCounts?FO (nPd : Nat) (cvT : ConstantVal md) (cs : List (ConstantVal md × Nat × Nat))
    (mI rP : Nat) : Option (Nat × Nat) := sorry

/-- First-order `nativeRecLpsOk` (uses `natListEqFO`). -/
@[inline] def nativeRecLpsOkFO (p : InductiveShape md) : Bool := sorry

/-- First-order `nativeCapsAt` (single-level `List` match + `Nat.beq`). -/
def nativeCapsAtFO (p : InductiveShape md) (isRec : Bool) : IndCaps md := sorry

/-- First-order `xs.all (fun x => x.fvarTypeD.constsResolve env₀)` via `trie₀`. -/
def allFvarTypeDResolveIdx (trie₀ : FinalTrie md) : List (Expr md) → Bool := sorry

/-- First-order `es.all (fun e => e.constsResolve env₀)` via `trie₀`. -/
def allExprResolveIdx (trie₀ : FinalTrie md) : List (Expr md) → Bool := sorry

/-- First-order `bodies.all (...)` for `checkStructProjTableFast`. -/
def allProjBodyOkIdx (lps : List LevelParam) (trie : FinalTrie md) (nP : Nat) :
    List (Expr md) → Bool := sorry

/-- First-order `(List.range nF).all (fun j => (env.find? (projFnName T j)).isNone)` via `trie`. -/
def allProjFnFreeIdx (trie : FinalTrie md) (T : Key md) : Nat → Bool := sorry

/-- First-order `Expr.recRulePlain` (zero `List.map`/`Option.map`/`List.beq` closures). -/
def recRulePlainFO (recTy : Expr md) (mI rP cnP : Nat) (cjLps : List LevelParam) : Bool := sorry

/-- First-order `structPsAt o nP`. -/
@[inline] def structPsAtFO (o nP : Nat) : List (Expr md) := sorry

/-- First-order `structCtorSpineAt`. -/
def structCtorSpineAtFO (C : Key md) (lps : List LevelParam) (o nP nF : Nat) : Expr md := sorry

/-- First-order `structFamI`. -/
def structFamIFO (T : Key md) (lps : List LevelParam) (nP nIdx e o : Nat) : Expr md := sorry

/-- First-order `structCtorResidOk`. -/
def structCtorResidOkFO (T : Key md) (lps : List LevelParam) (nP o nIdx : Nat) (cbody : Expr md) :
    Bool := sorry

/-- First-order `Expr.replacePisPw` (single-scrutinee `Nat` then `Expr`, zero `Option.map`). -/
def replacePisPwFO (pw : PropWhen) : Nat → Expr md → Expr md → Option (Expr md) := sorry

/-- First-order `Expr.pisToLamsPw` (single-scrutinee `Nat` then `Expr`, zero `Option.map`). -/
def pisToLamsPwFO (pw : PropWhen) : Nat → Expr md → Expr md → Option (Expr md) := sorry

/-- First-order `structMotiveTyI`. -/
def structMotiveTyIFO (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ℓ : Level) (itele : Expr md) : Option (Expr md) := sorry

/-- First-order `structRecPrefixAt`. -/
def structRecPrefixAtFO (nP n nF e : Nat) : List (Expr md) := sorry

/-- First-order inner fold of `structProjGuards`. -/
def structProjGuardFold (cty : Expr md) (nP : Nat) (sorts : List Level) (base : Level) :
    Nat → Level := sorry

/-- First-order outer accumulator of `structProjGuards`. -/
def structProjGuardsAcc (cty : Expr md) (nP : Nat) (sorts : List Level) :
    Nat → List Level → List Level := sorry

/-- First-order `structProjGuards`. -/
def structProjGuardsFO (cty : Expr md) (nP nF : Nat) (sorts : List Level) : List Level := sorry

/-- First-order `structProjBodiesGo` (single-scrutinee `Nat` then `Expr`). -/
def structProjBodiesGoFO (T : Key md) : Nat → Nat → Expr md → Option (List (Expr md)) := sorry

/-- First-order `structProjBodies` (zero `List.map`/`Option.map`). -/
def structProjBodiesFO (T : Key md) (nP nF : Nat) (cty : Expr md) : Option (Array (Expr md)) := sorry

/-- First-order `es.all (fun a => !a.mentionsConst T)`. -/
def allNoMentionsConst (T : Key md) : List (Expr md) → Bool := sorry

/-- First-order `recFamOk`. -/
def recFamOkFO (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat) (e : Expr md) : Bool := sorry

/-- Non-`∀` leaf classification helper for `recPositivityFO` (zero wildcard join point). -/
@[inline] def recPositivityLeafFO (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat)
    (e : Expr md) (k : Nat) : RecFieldKind := sorry

/-- First-order `recPositivity` (explicit 10-ctor `Expr` dispatch, zero wildcard join point). -/
def recPositivityFO (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat) :
    Expr md → Nat → RecFieldKind := sorry

/-- First-order `recFieldKind`. -/
def recFieldKindFO (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat) (dom : Expr md) :
    RecFieldKind := sorry

/-- First-order accumulator for `recCtorKinds`. -/
def recCtorKindsAcc (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr md) (cbs : List (Expr md × BinderMeta)) :
    Nat → List RecFieldKind → List RecFieldKind := sorry

/-- First-order `ks.map (fun _ => .negative)`. -/
def negateKindList : List RecFieldKind → List RecFieldKind := sorry

/-- First-order `recCtorKinds`. -/
def recCtorKindsFO (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (c : ConstantVal md × Nat) : Option (List RecFieldKind) := sorry

/-- First-order accumulator for `recIdxOf`. -/
def recIdxOfAcc (ks : List RecFieldKind) : Nat → List Nat → List Nat := sorry

/-- First-order `recIdxOf`. -/
def recIdxOfFO (ks : List RecFieldKind) : List Nat := sorry

/-- Direct structural `Expr.mentionsFvar` (zero `fvarLeaves` allocation, zero `List.any`). -/
def mentionsFvarFO (q : Nat) : Expr md → Bool := sorry

/-- First-order `ys.any (fun y => y.fvarTypeD.mentionsFvar q)`. -/
def anyFvarTypeDMentionsFvar (q : Nat) : List (Expr md) → Bool := sorry

/-- First-order indexed `Expr.constsResolveShallow`. -/
@[inline] def constsResolveShallowIdx (trie : FinalTrie md) (e : Expr md) : Bool := sorry

/-- First-order `es.all (fun e => e.constsResolveShallow env₀)` via `trie`. -/
def allExprResolveShallowIdx (trie : FinalTrie md) : List (Expr md) → Bool := sorry

/-- First-order `as.all (fun a => a.fvarTypeD.constsResolveShallow env₀)` via `trie`. -/
def allFvarTypeDResolveShallowIdx (trie : FinalTrie md) : List (Expr md) → Bool := sorry

/-- First-order indexed field loop of `nativeOpenedOk`. -/
def nativeOpenedFieldsOkIdx (trie₀ : FinalTrie md) (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (fvsP xFvs : List (Expr md)) (xrest : Expr md)
    (ks : List RecFieldKind) : Nat → Bool := sorry

/-- First-order indexed `nativeOpenedOk`. -/
def nativeOpenedOkIdx (trie₀ : FinalTrie md) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr md) (nF : Nat) (ks : List RecFieldKind) : Bool := sorry

/-- First-order indexed loop of `nativeFieldsOk`. -/
def nativeFieldsOkAtIdx (trie₀ : FinalTrie md) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) : Nat → Bool := sorry

/-- First-order indexed `nativeFieldsOk`. -/
def nativeFieldsOkIdx (trie₀ : FinalTrie md) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) : Bool := sorry

/-- First-order `ks.any (fun k => k == .recursive || k == .reflexive)`. -/
def kindListIsRec : List RecFieldKind → Bool := sorry

/-- First-order `nativeIsRec`. -/
def nativeIsRecFO : List (List RecFieldKind) → Bool := sorry

/-- First-order `nativeCaps`. -/
@[inline] def nativeCapsFO (p : NativeParts md) : IndCaps md := sorry

/-- First-order `bs.any (fun b => b.1.mentionsConst T)`. -/
def bindersAnyMentionsConst (T : Key md) : List (Expr md × BinderMeta) → Bool := sorry

/-- First-order `nativeRawRec`. -/
def nativeRawRecFO (p : NativeParts md) : Bool := sorry

/-- First-order loop of `nativeRecPinOk`. -/
def nativeRecPinOkAtFO (rules : List (RecRule md)) (cs : List (ConstantVal md × Nat × Nat)) :
    Nat → Bool := sorry

/-- First-order `sumSplit` (single-level `List` then `ConstantInfo`, zero `Option.map`). -/
def sumSplitFO : List (ConstantInfo md) →
    Option (List (ConstantVal md × Nat × Nat) × ConstantVal md × Nat × Nat × List (RecRule md)) := sorry

/-- First-order `nativeRecPinOk`. -/
def nativeRecPinOkFO (p : InductiveShape md) (block : List (ConstantInfo md)) : Bool := sorry

/-- First-order `cs.all (...)` in `nativeShape?`. -/
def allShapeCtorsOk (nP : Nat) (lps : List LevelParam) :
    List (ConstantVal md × Nat × Nat) → Bool := sorry

/-- First-order `cs.map (fun c => (c.1, c.2.2))`. -/
def mapShapeCtors : List (ConstantVal md × Nat × Nat) → List (ConstantVal md × Nat) := sorry

/-- First-order `rules.map (·.rhs)`. -/
def mapRuleRhss : List (RecRule md) → List (Expr md) := sorry

/-- First-order `nativeShape?`. -/
def nativeShape?FO (nPd : Nat) (block : List (ConstantInfo md)) : Option (InductiveShape md) := sorry

/-- First-order `nativeParts?` (zero `List.map`/`List.all`/`Option.map`). -/
def nativeParts?FO (nPd : Nat) (block : List (ConstantInfo md)) : Option (NativeParts md) := sorry

/-- First-order `ctorsA.mapM (recCtorKinds T lps nP nIdx)`. -/
def mapRecCtorKinds (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) :
    List (ConstantVal md × Nat) → Option (List (List RecFieldKind)) := sorry

/-- First-order `ks.any (· == .negative)`. -/
def kindListAnyNeg : List RecFieldKind → Bool := sorry

/-- First-order `kinds.any (fun ks => ks.any (· == .negative))`. -/
def kindsAnyNeg : List (List RecFieldKind) → Bool := sorry

/-- First-order `ks.any (· == .unsupported)`. -/
def kindListAnyUnsup : List RecFieldKind → Bool := sorry

/-- First-order `kinds.any (fun ks => ks.any (· == .unsupported))`. -/
def kindsAnyUnsup : List (List RecFieldKind) → Bool := sorry

/-- First-order `ctorsA.all (fun c => Expr.recRulePlain recTy mI rP nP c.1.levelParams)`. -/
def allRecRulePlain (recTy : Expr md) (mI rP nP : Nat) : List (ConstantVal md × Nat) → Bool := sorry

/-- First-order `nativeCtors4`. -/
def nativeCtors4FO (cs : List (ConstantVal md × Nat)) (kss : List (List RecFieldKind)) :
    List (Key md × Nat × Expr md × List Nat) := sorry

/-- First-order indexed twin of `recRuleKOf`. -/
def recRuleKOfIdx (trie : FinalTrie md) (ctor : Key md) : Bool := sorry

/-- First-order indexed twin of `recRuleEtaOf`. -/
def recRuleEtaOfIdx (trie : FinalTrie md) (recName ctor : Key md) : Bool := sorry

/-- First-order indexed twin of `recRuleBits`. -/
def recRuleBitsIdx (trie : FinalTrie md) (recName : Key md) (rl : RecRule md) : RecRule md := sorry

/-- First-order indexed twin of `sumRules`. -/
def sumRulesIdx (trie : FinalTrie md) (recName : Key md)
    (nP mI rP : Nat) (recTy : Expr md)
    (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)) : List (RecRule md) := sorry

/-- First-order indexed twin of `Env.findCV?`. -/
def findCVIdx (trie : FinalTrie md) (n : Key md) : Option (ConstantVal md) := sorry

/-- First-order block-local key renaming (`fun n => if blockNames.contains n then auxKey n .model else n`). -/
@[inline] def renameKeyBlock (blockNames : List (Key md)) (n : Key md) : Key md := sorry

/-- First-order `Expr.renameConsts (renameKeyBlock blockNames)`. -/
def renameConstsBlock (blockNames : List (Key md)) : Expr md → Expr md := sorry

/-- First-order `pins.map (fun p => Expr.instSpine vals top (p.renameConsts (renameKeyBlock blockNames)))`. -/
def mapInstSpineBlock (blockNames : List (Key md)) (vals : List (Expr md)) (top : Nat) :
    List (Expr md) → List (Expr md) := sorry

/-- First-order `pins.map (fun p => Expr.instSpine vals top p)`. -/
def mapInstSpinePlain (vals : List (Expr md)) (top : Nat) : List (Expr md) → List (Expr md) := sorry

/-! ## First-order `NativeParts` recursor/rule generators (zero `List.map`/`Option.bind` closures) -/

/-- First-order accumulator for `structTeleAt`. -/
def structTeleAtAcc (nF o i l : Nat) (pw : PropWhen) (tele : List (Expr md × BinderMeta)) :
    Nat → List (Expr md × BinderMeta) → List (Expr md × BinderMeta) := sorry

/-- First-order twin of `structTeleAt`. -/
def structTeleAtFast (nF o i l : Nat) (pw : PropWhen) (tele : List (Expr md × BinderMeta)) :
    List (Expr md × BinderMeta) := sorry

/-- First-order twin of `structIhApp`. -/
def structIhAppFast (recC : Key md) (rlvls : List Level) (pw : PropWhen) (nP n nF i : Nat)
    (tele : List (Expr md × BinderMeta)) (idx : List (Expr md)) : Expr md := sorry

/-- First-order `recIdx.map (fun i => structIhApp ... (structFieldTeleOf ...) (structFieldIdxOf ...))`. -/
def mapStructIhAppsFast (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n nF : Nat) (cty : Expr md) : List Nat → List (Expr md) := sorry

/-- First-order twin of `structRuleBodyR` at constructor type `cty`. -/
def structRuleBodyRFast (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n nF j : Nat) (recIdx : List Nat) (cty : Expr md) : Expr md := sorry

/-- First-order twin of `structIhPis` at constructor type `cty`. -/
def structIhPisFast (nF o : Nat) (pw : PropWhen) (cty : Expr md) (nP : Nat) :
    List Nat → Nat → Expr md → Expr md := sorry

/-- First-order twin of `structMinorTyR`. -/
def structMinorTyRFast (C : Key md) (lps : List LevelParam) (nP nF o : Nat) (pw : PropWhen)
    (cty : Expr md) (recIdx : List Nat) : Option (Expr md) := sorry

/-- First-order twin of `structMinorsPisR`. -/
def structMinorsPisRFast (lps : List LevelParam) (nP : Nat) (pw : PropWhen) :
    List (Key md × Nat × Expr md × List Nat) → Nat → Expr md → Option (Expr md) := sorry

/-- First-order twin of `structMinorsLamsR`. -/
def structMinorsLamsRFast (lps : List LevelParam) (nP : Nat) (pw : PropWhen) :
    List (Key md × Nat × Expr md × List Nat) → Nat → Expr md → Option (Expr md) := sorry

/-- First-order twin of `structRecTyR`. -/
def structRecTyRFast (T : Key md) (lps : List LevelParam) (elim : LevelParam) (large : Bool)
    (nP nIdx : Nat) (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat)) :
    Option (Expr md) := sorry

/-- First-order twin of `structRecRhsR`. -/
def structRecRhsRFast (T : Key md) (lps : List LevelParam) (elim : LevelParam) (large : Bool)
    (nP nIdx : Nat) (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) (j : Nat) : Option (Expr md) := sorry

/-- First-order binder-type prefix comparison for `nativeRulePrefixOkFast`. -/
def binderDomsResetEqAt (rbs tbs : List (Expr md × BinderMeta)) (rOff : Nat) : Nat → Bool := sorry

/-- First-order twin of `nativeRulePrefixOk`. -/
def nativeRulePrefixOkFast (recTy : Expr md) (nP n j nF : Nat) (rhs : Expr md) : Bool := sorry

/-- First-order loop for `nativeRulesOkFast`. -/
def nativeRulesOkAtFast (recC : Key md) (rlvls : List Level) (pw : PropWhen) (nP n : Nat)
    (cs : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) (rhss : List (Expr md))
    (recTy : Expr md) : Nat → Bool := sorry

/-- First-order twin of `nativeRulesOk`. -/
def nativeRulesOkFast (recC : Key md) (rlvls : List Level) (pw : PropWhen) (nP n : Nat)
    (cs : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) (rhss : List (Expr md))
    (recTy : Expr md) : Bool := sorry

/-- First-order `pins.all (fun p => !p.hasFvar && ...)` for `nestedRuleShapeFast`. -/
def allNestedPinsOkIdx (trieSelf : FinalTrie md) (rP : Nat) (lps : List LevelParam) :
    List (Expr md) → Bool := sorry

/-- First-order `lvls.all (Level.allParamsDefined lps)`. -/
def allLevelsParamsDefined (lps : List LevelParam) : List Level → Bool := sorry

/-- First-order twin of `nestedRuleShape` (zero `List.map`/`List.all`/`DecidableEq` closures). -/
def nestedRuleShapeFast (trie' trieSelf : FinalTrie md) (cvName : Key md)
    (lps : List LevelParam) (tyA : Expr md) (mI rP cnP j : Nat) :
    Option (List Level × List (Expr md)) := sorry

/-! ## Concrete first-order `SilentM` constant & inductive checks -/

/-- Concrete first-order `checkConstantVal` at constant fuel `2^40` over `trie`. -/
def checkConstantValFast (trie : FinalTrie md) (cv : ConstantVal md)
    (natOps : Bool := true) : SilentM md (ConstantVal md) := sorry

/-- Concrete first-order `checkStructDomsAt` over `trie`. -/
def checkStructDomsAtFast (trie : FinalTrie md) (off : Nat)
    (fvs doms : List (Expr md)) (natOps : Bool := true) : Nat → SilentM md Unit := sorry

/-- Concrete first-order `checkStructProjTable`. -/
def checkStructProjTableFast (T C : Key md) (lps : List LevelParam) (nP nF : Nat)
    (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md) (env : Env md) :
    SilentM md (Env md) := sorry

/-- Concrete first-order `whnfTelescope` over `trie`. -/
def whnfTelescopeFast (trie : FinalTrie md) (natOps : Bool := true) :
    Nat → Nat → Expr md → SilentM md (List (Expr md × BinderMeta) × Level) := sorry

/-- Concrete first-order `checkSumTele` over `trie` (fallback helper avoids wildcard join point). -/
@[inline] def checkSumTeleFallbackFast (trie : FinalTrie md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) (natOps : Bool := true) : SilentM md (ConstantVal md × Level) := sorry

/-- Concrete first-order `checkSumTele` over `trie`. -/
def checkSumTeleFast (trie : FinalTrie md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) (natOps : Bool := true) : SilentM md (ConstantVal md × Level) := sorry

/-- First-order `InductiveShape.withSort` using `levelIsZeroFO` (zero `Level.simplify`/`Level.decEq`). -/
@[inline] def inductiveShapeWithSortFO (p : InductiveShape md) (s : Level) : InductiveShape md := sorry

/-- Concrete first-order `checkSumInd` at `nativeCapsAtFO · isRec`. -/
def checkSumIndFast (env : Env md) (p : InductiveShape md) (isRec : Bool)
    (natOps : Bool := true) :
    SilentM md (Env md × ConstantVal md × InductiveShape md) := sorry

/-- Concrete first-order `checkStructFieldSortsI` over `trie`. -/
def checkStructFieldSortsIFast (trie : FinalTrie md) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) (natOps : Bool := true) :
    Nat → SilentM md (List Level) := sorry

/-- Concrete first-order `normPosDom` over `trie`. -/
def normPosDomFast (trie : FinalTrie md) (T : Key md) (natOps : Bool := true) :
    Nat → Nat → Expr md → SilentM md (Expr md) := sorry

/-- Concrete first-order `normFieldDoms` over `trie`. -/
def normFieldDomsFast (trie : FinalTrie md) (T : Key md) (natOps : Bool := true) :
    Nat → Nat → Expr md → SilentM md (List (Expr md × BinderMeta) × Expr md) := sorry

/-- Concrete first-order `normCtorVal` over `trie`. -/
def normCtorValFast (trie : FinalTrie md) (T : Key md) (nP nF : Nat)
    (cvC cvCa : ConstantVal md) (natOps : Bool := true) : SilentM md (ConstantVal md) := sorry

/-- Concrete first-order `checkSumCtor` over `(trie₀, trie)`. -/
def checkSumCtorFast (trie₀ trie : FinalTrie md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) (natOps : Bool := true) :
    SilentM md (ConstantVal md × List Level) := sorry

/-- Concrete first-order `checkSumCtors` over `(trie₀, trie)`. -/
def checkSumCtorsFast (trie₀ trie : FinalTrie md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) (natOps : Bool := true) :
    List (ConstantVal md × Nat) → SilentM md (List (ConstantVal md × Nat) × List (List Level)) := sorry

/-- Concrete first-order `checkNativeRules` over `trieR`. -/
def checkNativeRulesFast (trieR : FinalTrie md) (rlps : List LevelParam) (T : Key md)
    (lps : List LevelParam) (elim : LevelParam) (large : Bool) (nP nIdx : Nat)
    (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) : Nat → Nat → SilentM md (List (Expr md)) := sorry

/-- Concrete first-order `checkNativeRec`. -/
def checkNativeRecFast (env : Env md) (p : NativeParts md)
    (cvTa : ConstantVal md) (ctorsA : List (ConstantVal md × Nat))
    (natOps : Bool := true) :
    SilentM md (ConstantVal md × List (Expr md)) := sorry

/-- Concrete first-order `checkNativeTable`. -/
def checkNativeTableFast (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat))
    (sortss : List (List Level)) (env : Env md) : SilentM md (Env md) := sorry

/-- Concrete first-order `classifyFixKinds`. -/
def classifyFixKindsFast (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) : SilentM md (List (List RecFieldKind)) := sorry

/-- Concrete first-order `checkNativePass`. -/
def checkNativePassFast (env : Env md) (p₀ : NativeParts md) (isRec : Bool)
    (natOps : Bool := true) :
    SilentM md (NativePass md (Env md) × Bool) := sorry

/-- Concrete first-order `checkNativeTail`. -/
def checkNativeTailFast (env : Env md) (q : NativePass md (Env md))
    (natOps : Bool := true) : SilentM md (Env md) := sorry

/-- **Concrete first-order `checkNative`**: zero `[Monad m]`, zero `CheckerOps`,
zero closure dispatch, literal `2^40` fuel into `CoreFast`/`LevelFast`. -/
def checkNativeFast (env : Env md) (p₀ : NativeParts md)
    (natOps : Bool := true) : SilentM md (Env md) := sorry

/-! ## Concrete first-order `SilentM` modeled-inductive checker (`checkModeledFO`) -/

/-- Concrete first-order `checkDefEqList` over `trie`. -/
def checkDefEqListFast (trie : FinalTrie md) (depth : Nat)
    (as bs : List (Expr md)) (natOps : Bool := true) : SilentM md Unit := sorry

/-- Concrete first-order `checkAnnotList` over `trie`. -/
def checkAnnotListFast (trie : FinalTrie md) (depth : Nat) (natOps : Bool := true) :
    List (Expr md) → SilentM md Unit := sorry

/-- Concrete first-order `checkTypedList` over `trie`. -/
def checkTypedListFast (trie : FinalTrie md) (depth : Nat)
    (as ts : List (Expr md)) (natOps : Bool := true) : SilentM md Unit := sorry

/-- Concrete first-order `checkIotaSidesTy .verified` over `trieSelf` (`ℓA`/`cvName` are
carried only to mirror the reference signature). -/
def checkIotaSidesTyFast (trieSelf : FinalTrie md) (depth : Nat)
    (alphaS lhsS rhsS : Expr md) (_ℓA : Level) (_cvName : Key md)
    (natOps : Bool := true) : SilentM md Unit := sorry

/-- Concrete first-order `checkIotaThm .verified` over `(trie', trieSelf)`, mirroring the
reference statement order one step at a time. -/
def checkIotaThmFast (trie' trieSelf : FinalTrie md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (cvj : ConstantVal md)
    (cnP cnF : Nat) (rhsA : Expr md) (natOps : Bool := true) : SilentM md Unit := sorry

/-- Concrete first-order `checkIotaThmN .verified` over `(trie', trieSelf)`, mirroring the
reference statement order one step at a time. -/
def checkIotaThmNFast (trie' trieSelf : FinalTrie md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (cvj : ConstantVal md)
    (cnP cnF : Nat) (rhsA : Expr md) (natOps : Bool := true) : SilentM md (RecRuleFire md) := sorry

/-- Concrete first-order `checkIotaRule .verified` over `(trie', trieSelf)`. -/
def checkIotaRuleFast (trie' trieSelf : FinalTrie md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (natOps : Bool := true) : SilentM md (RecRule md) := sorry

/-- Concrete first-order `checkIotaRules .verified` over `(trie', trieSelf)`. -/
def checkIotaRulesFast (trie' trieSelf : FinalTrie md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP : Nat) (natOps : Bool := true) :
    Nat → List (RecRule md) → SilentM md (List (RecRule md)) := sorry

/-- Concrete first-order `checkMemberVal` over `trie'`. -/
def checkMemberValFast (blockNames : List (Key md)) (trie' : FinalTrie md)
    (cv : ConstantVal md) (natOps : Bool := true) : SilentM md (ConstantVal md) := sorry

/-- Concrete first-order `checkIndMember`. -/
def checkIndMemberFast (blockNames : List (Key md)) (caps : IndCaps md)
    (env' : Env md) (ci : ConstantInfo md) (natOps : Bool := true) : SilentM md (Env md) := sorry

/-- Concrete first-order `nonrecs.foldlM (checkIndMember ops blockNames caps) env`. -/
def checkIndMembersFast (blockNames : List (Key md)) (caps : IndCaps md)
    (natOps : Bool := true) :
    Env md → List (ConstantInfo md) → SilentM md (Env md) := sorry

/-- Concrete first-order `provisionRecs`. -/
def provisionRecsFast (blockNames : List (Key md)) (natOps : Bool := true) :
    Env md → List (ConstantInfo md) →
    SilentM md (Env md × List (ConstantVal md × Nat × Nat × List (RecRule md))) := sorry

/-- Concrete first-order `checked.foldlM ...` in `checkIndRecs`. -/
def installModeledRecsFast (trie₂ trieSelf : FinalTrie md) (blockNames : List (Key md))
    (natOps : Bool := true) :
    Env md → List (ConstantVal md × Nat × Nat × List (RecRule md)) → SilentM md (Env md) := sorry

/-- Concrete first-order `checkIndRecs .verified`. -/
def checkIndRecsFast (blockNames : List (Key md)) (env₂ : Env md)
    (recs : List (ConstantInfo md)) (natOps : Bool := true) : SilentM md (Env md) := sorry

/-- **Concrete first-order `checkModeledFast`**: zero `[Monad m]`, zero `CheckerOps`,
zero closure dispatch, literal `2^40` fuel into `CoreFast`/`LevelFast`. -/
def checkModeledFO (env : Env md) (block : List (ConstantInfo md))
    (natOps : Bool := true) : SilentM md (Env md) := sorry

end Ix.Kernel
