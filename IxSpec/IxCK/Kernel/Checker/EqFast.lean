module

public import IxCK.Kernel.Env.KeyTrie
public import IxCK.Kernel.Checker
public import IxCK.Kernel.Checker.SubstFast
public import IxCK.Kernel.Checker.Utf8Nat

@[expose] public section

/-!
# First-order structural equality, membership, and spec helpers

Provides zero-closure, single-scrutinee first-order twins for every
`DecidableEq`, `List.beq`, `List.contains`, `List.map`, `List.all`,
`List.foldr`, `PropWhen.bindZ`, `Canon.canonNameMap`, and `Role.spec`
operation reachable from the certified fast checker (`CoreFast`, `LevelFast`,
`Env/Indexed`, `NativeFast`, `EvidencePure`, `Indexed`, `TrieCheck`, and
`IxVM` wire validation).

Exact equivalences with the specification definitions are proved in
`IxCK/Kernel/Verify/EqFast.lean`.
-/

namespace Ix.Kernel

/-! ## First-order `Nat`, `Key`, and `Option` equalities & memberships -/

/-- First-order equality on `List Nat` (nested single-scrutinee `match`, zero `List.beq`). -/
def natListEqFO : List Nat → List Nat → Bool := sorry

/-- First-order membership in `List Nat` (replaces `List.contains` without `BEq` closure). -/
def natListContainsFO : List Nat → Nat → Bool := sorry

/-- First-order subset test `∀ x ∈ xs, x ∈ params`. -/
def natListSubsetFO (params : List Nat) : List Nat → Bool := sorry

/-- First-order duplicate-free check (`= LevelParam.nodup`). -/
def natListNodupFO : List LevelParam → Bool := sorry

/-- First-order equality on `List (Key md)`. -/
def keyListEqFO : List (Key md) → List (Key md) → Bool := sorry

/-- First-order membership in `List (Key md)` (replaces `List.contains` without `Key.decEq`). -/
def keyListContainsFO : List (Key md) → Key md → Bool := sorry

/-- First-order equality on `Option (Key md)`. -/
def optKeyEqFO : Option (Key md) → Option (Key md) → Bool := sorry

/-- First-order `Bool` equality (avoids polymorphic `BEq.beq`). -/
@[inline] def boolEqFO (a b : Bool) : Bool := sorry

/-! ## First-order `Level` and `PropWhen` operations -/

/-- First-order structural equality on `Level` (nested single-scrutinee `match`, zero `DecidableEq`). -/
def levelEqFO : Level → Level → Bool := sorry

/-- First-order structural equality on `List Level`. -/
def levelListEqFO : List Level → List Level → Bool := sorry

/-- First-order `Level.allParamsDefined`. -/
def levelAllParamsDefinedFO (params : List LevelParam) : Level → Bool := sorry

/-- First-order `us.all (Level.allParamsDefined params)`. -/
def levelListAllParamsDefinedFO (params : List LevelParam) : List Level → Bool := sorry

/-- First-order `Level` literal checks (`= .zero` and `= .succ .zero`). -/
@[inline] def levelIsZeroLitFO : Level → Bool := sorry

@[inline] def levelIsOneLitFO : Level → Bool := sorry

/-- First-order `Level.subst.go` (nested single-scrutinee `match`, zero `Nat.decEq`). -/
def levelSubstGoFO : List LevelParam → List Level → LevelParam → Level := sorry

/-- First-order `Level.subst` (zero `Level.subst.go` 2-tuple matcher). -/
def levelSubstFO (ks : List LevelParam) (vs : List Level) : Level → Level := sorry

/-- Helper for `levelCombiningFO` when the left operand is non-`.zero` and non-`.succ`. -/
@[inline] def levelCombiningNonZeroFO (l r : Level) : Level := sorry

/-- First-order `Level.combining` (nested single-scrutinee `match`, zero 2-tuple matcher). -/
def levelCombiningFO : Level → Level → Level := sorry

/-- First-order `Level.simplify` (zero `Level.decEq`, zero 2-tuple matcher). -/
def levelSimplifyFO : Level → Level := sorry

/-- First-order `Level.isZero` (zero `Level.decEq`). -/
@[inline] def levelIsZeroFO (l : Level) : Bool := sorry

/-- First-order `vs.map (Level.subst ks us)`. -/
def levelSubstListFO (ks : List LevelParam) (us : List Level) : List Level → List Level := sorry

/-- First-order `ps.map (fun p => Level.subst lps us (.param p))`. -/
def levelSubstParamsFO (lps : List LevelParam) (us : List Level) :
    List LevelParam → List Level := sorry

/-- First-order `PropWhen.isProp` (`= pw == .ifAllZero []`, zero `PropWhen.decEq`). -/
@[inline] def pwIsPropFO (pw : PropWhen) : Bool := sorry

/-- First-order equality on `PropWhen` via its canonical `toList?` projection. -/
def pwEqFO (a b : PropWhen) : Bool := sorry

/-- First-order `PropWhen.paramsDefined`. -/
def pwParamsDefinedFO (params : List LevelParam) (pw : PropWhen) : Bool := sorry

/-- First-order fold of `PropWhen.inter` for `Level.substPW` (zero `bindZ` closure). -/
def substPWListFO (ks : List LevelParam) (vs : List Level) : List LevelParam → PropWhen := sorry

/-- First-order `Level.substPW`. -/
def substPWFO (ks : List LevelParam) (vs : List Level) (pw : PropWhen) : PropWhen := sorry

/-- First-order `capsNeverZero`. -/
@[inline] def capsNeverZeroFO (lps : List LevelParam) (us : List Level) (caps : IndCaps md) : Bool := sorry

/-- First-order equality on `IndCaps md` (zero `IndCaps.decEq`). -/
def indCapsEqFO (a b : IndCaps md) : Bool := sorry

/-! ## First-order `Literal`, `BinderMeta`, `LetMeta`, and `Expr` operations -/

/-- First-order equality on `Literal` (nested single-scrutinee `match`, zero `DecidableEq`). -/
def litEqFO (a b : Literal) : Bool := sorry

/-- First-order equality on `BinderMeta` (`display` is a subsingleton). -/
@[inline] def binderMetaEqFO (a b : BinderMeta) : Bool := sorry

/-- First-order equality on `LetMeta` (`display` is a subsingleton). -/
@[inline] def letMetaEqFO (a b : LetMeta) : Bool := sorry

/-- First-order structural equality on `Expr md` (nested single-scrutinee `match`
over all 10 constructors, zero `Expr.decEq`, zero `List.beq`, zero closures). -/
def exprEqFO : Expr md → Expr md → Bool := sorry

/-- First-order equality on `List (Expr md)`. -/
def exprListEqFO : List (Expr md) → List (Expr md) → Bool := sorry

/-- First-order membership in `List (Expr md)`. -/
def exprListContainsFO : List (Expr md) → Expr md → Bool := sorry

/-- First-order equality on `(Nat × Expr md)` fvar leaves. -/
@[inline] def fvarLeafEqFO (a b : Nat × Expr md) : Bool := sorry

/-- First-order membership in `List (Nat × Expr md)`. -/
def fvarLeafContainsFO : List (Nat × Expr md) → (Nat × Expr md) → Bool := sorry

/-- First-order `xs.all (fun l => ys.contains l)` without `Prod`/`Expr` `BEq` closures. -/
def fvarLeavesSubsetFO : List (Nat × Expr md) → List (Nat × Expr md) → Bool := sorry

/-- First-order `Expr.quickPair` (nested single-scrutinee `match`, zero 2-tuple matcher). -/
def exprQuickPairFO (a b : Expr md) : Bool := sorry

/-- First-order `Expr.isBoolTrue` (zero `Key.decEq`). -/
def exprIsBoolTrueFO : Expr md → Bool := sorry

/-- First-order `rawNatLit?` (zero `Key.decEq`). -/
def rawNatLit?FO : Expr md → Option Nat := sorry

/-- First-order `Expr.mentionsConst` (explicit 10 constructors, zero `Key.decEq`). -/
def exprMentionsConstFO (T : Key md) : Expr md → Bool := sorry

/-- Check whether `params` equals the contiguous range `[i, i+1, ..., i+k-1]`,
returning `some (i + k)`. -/
def levelParamsRangeFrom (i : Nat) : List LevelParam → Option Nat := sorry

/-- O(|params|) contiguous-range classifier for declaration level-parameter lists:
returns `some n` iff `params` is `[0, ..., n - 1]` or `[n - 1, 0, ..., n - 2]`
(covering 100% of Lean/Ixon declarations including large eliminators), certifying
`∀ p, p ∈ params ↔ p < n`. -/
@[inline] def levelParamsRangeLen (params : List LevelParam) : Option Nat := sorry

/-- Guarded first-order `Expr.allLevelParamsDefined` fallback for non-contiguous
`params` (O(1) subtree skip whenever `exprMaxLevelParamFO e = 0`, zero
`List.all` / `List.contains`). -/
def exprAllLevelParamsDefinedGoFO (params : List LevelParam) (e : Expr md) : Bool := sorry

/-- First-order `Expr.allLevelParamsDefined` backed by 1-argument pointer-memoized
`exprMaxLevelParamFO`: O(1) comparison `m ≤ n` whenever `params` is a contiguous
range `[0..n-1]` (or large-eliminator `[n-1, 0..n-2]`), with exact fallback to
`exprAllLevelParamsDefinedGoFO` for arbitrary non-contiguous `params`. -/
@[inline] def exprAllLevelParamsDefinedFO (params : List LevelParam) (e : Expr md) : Bool := sorry

/-- Guarded first-order `Expr.instantiateLevelParams` (O(1) subtree skip whenever
`exprMaxLevelParamFO e = 0`, zero `List.map` / `PropWhen.bindZ` closures). -/
def exprInstLevelParamsGoFO (ks : List LevelParam) (us : List Level) (e : Expr md) : Expr md := sorry

/-- First-order `Expr.instantiateLevelParams` (O(1) short-circuit on `ks = []`
or `exprMaxLevelParamFO e = 0`). -/
@[inline] def exprInstLevelParamsFO (ks : List LevelParam) (us : List Level)
    (e : Expr md) : Expr md := sorry

/-- First-order `Expr.erasePwEq` (nested single-scrutinee `match`, zero `DecidableEq`). -/
def exprErasePwEqFO : Expr md → Expr md → Bool := sorry

/-- First-order `Expr.stripLams` (zero `Option.map` closure). -/
def stripLamsFO : Nat → Expr md → Option (List (Expr md × BinderMeta) × Expr md) := sorry

/-- First-order `Expr.stripPis` (zero `Option.map` closure). -/
def stripPisFO : Nat → Expr md → Option (List (Expr md × BinderMeta) × Expr md) := sorry

/-- First-order `Expr.instPisAt` (zero `Option.map` closure, guarded `instantiate1FO`). -/
def instPisAtFO : List (Expr md) → Expr md → Option (List (Expr md) × Expr md) := sorry

/-- First-order `Expr.instLamsAt` (zero `Option.map` closure, guarded `instantiate1FO`). -/
def instLamsAtFO : List (Expr md) → Expr md → Option (List (Expr md) × Expr md) := sorry

/-- First-order `Expr.piSortTeleLen?` (zero `Option.map` closure). -/
def piSortTeleLenFO : Expr md → Option Nat := sorry

/-- First-order `ProjEntry.typeAt` using `exprInstLevelParamsFO`. -/
@[inline] def projEntryTypeAtFO (entry : ProjEntry md) (us : List Level)
    (targs : List (Expr md)) (pe : Expr md) : Expr md := sorry

/-- Guarded `ProjEntry.typeAt` using structurally-recursive `instantiateListClosedFO`
(returns `none` only if `pe` or any `targs` entry has loose bound variables, avoiding
`Expr.instantiateList` / `WellFounded.fix` in the compiled fast kernel). -/
@[inline] def projEntryTypeAtClosedFO? (entry : ProjEntry md) (us : List Level)
    (targs : List (Expr md)) (pe : Expr md) : Option (Expr md) := sorry

/-- Reversed-spine twin of `projEntryTypeAtClosedFO?`: accepts `targsRev` directly
from 1-arg `collectAppSpineRev` with zero `List.reverse` allocation. -/
@[inline] def projEntryTypeAtClosedRevFO? (entry : ProjEntry md) (us : List Level)
    (targsRev : List (Expr md)) (pe : Expr md) : Option (Expr md) := sorry

/-- First-order `piResidual` (single-scrutinee `List` then `Expr`, guarded `instantiate1FO`). -/
def piResidualFO (e : Expr md) : List (Expr md) → Option (Expr md) := sorry

/-- First-order `recRuleK` (zero nested list pattern). -/
@[inline] def recRuleKFO : List (RecRule md) → Bool := sorry

/-- First-order `rl.fire == .inert`. -/
@[inline] def recRuleFireIsInertFO : RecRuleFire md → Bool := sorry

/-- First-order `pins.map (fun p => Expr.instSpine (args.take rP) (rP - 1) (p.instantiateLevelParams lps us))`. -/
def recFirePinsFO (lps : List LevelParam) (us : List Level)
    (prefixArgs : List (Expr md)) (top : Nat) : List (Expr md) → List (Expr md) := sorry

/-- First-order `recFireComparands` (zero `List.map` closures). -/
def recFireComparandsFO (rl : RecRule md) (lps : List LevelParam)
    (us : List Level) (cvjLps : List LevelParam) (args : List (Expr md))
    (rP : Nat) : List Level × List (Expr md) := sorry

/-- First-order `Expr.substConst0` (zero `Key.decEq` / `List.decEq`). -/
def exprSubstConst0FO (n : Key md) (r : Expr md) : Expr md → Expr md := sorry

/-- First-order `Expr.substConstAll` (zero `Key.decEq` / `List.decEq`). -/
def exprSubstConstAllFO (n : Key md) (r : Expr md) : Expr md → Expr md := sorry

/-- First-order `List Char` fold for `strLitToConstructor` (zero `List.foldr` closure). -/
def strLitToConstructorListFO : List Char → Expr md := sorry

/-- First-order `strLitToConstructor` decoded directly from UTF-8 bytes using pure `Nat`
arithmetic (zero `String.toList`, zero `Char`, zero `UInt32`, zero `Nat.pow`). -/
@[inline] def strLitToConstructorFO (s : String) : Expr md := sorry

/-! ## First-order `RecFieldKind`, `Nat`/String literal guards, and `Eq` check -/

/-- Numeric tag of `RecFieldKind` (`0..4`). -/
@[inline] def recFieldKindTag : RecFieldKind → Nat := sorry

/-- First-order equality on `RecFieldKind` (zero `DecidableEq`). -/
@[inline] def recFieldKindEqFO (a b : RecFieldKind) : Bool := sorry

/-- First-order `ConstantVal` structural equality. -/
def constantValEqFO (a b : ConstantVal md) : Bool := sorry

/-- First-order `ConstantVal.matchesPin` (zero `Key.decEq`, `List.decEq`, `Expr.beq`). -/
def constantValMatchesPinFO (cv pin : ConstantVal md) : Bool := sorry

/-- First-order equality on `ReducibilityHint` (nested single-scrutinee `match`). -/
def reducibilityHintEqFO (a b : ReducibilityHint) : Bool := sorry

/-- First-order `ReducibilityHint.lt` (nested single-scrutinee `match`, zero 2-tuple matcher). -/
def reducibilityHintLtFO (a b : ReducibilityHint) : Bool := sorry

/-- First-order equality on `RecRuleFire md` (nested single-scrutinee `match`). -/
def recRuleFireEqFO (a b : RecRuleFire md) : Bool := sorry

/-- First-order equality on `RecRule md`. -/
def recRuleEqFO (a b : RecRule md) : Bool := sorry

/-- First-order equality on `List (RecRule md)`. -/
def recRuleListEqFO : List (RecRule md) → List (RecRule md) → Bool := sorry

/-- First-order equality on `ProjTable md` (zero `Array.decEq`). -/
def projTableEqFO (a b : ProjTable md) : Bool := sorry

/-- First-order structural equality on `ConstantInfo md` (nested single-scrutinee `match`,
zero `ConstantInfo.decEq`). -/
def constantInfoEqFO (a b : ConstantInfo md) : Bool := sorry

/-- First-order check `o == some ref` on `Option (ConstantInfo md)`. -/
@[inline] def optConstantInfoEqFO (o : Option (ConstantInfo md)) (ref : ConstantInfo md) : Bool := sorry

/-- First-order check `o == some eqA` (zero `ConstantInfo.decEq`). -/
@[inline] def optIsEqAFO (o : Option (ConstantInfo md)) : Bool := sorry

/-- First-order equality on `List (ConstantInfo md)`. -/
def constantInfoListEqFO : List (ConstantInfo md) → List (ConstantInfo md) → Bool := sorry

/-- First-order `indParamsOk` (zero `List.all` / `Option.map` closures). -/
def indParamsOkFO (nP : Nat) : List (ConstantInfo md) → Bool := sorry

/-- First-order `kind == .quotK` (explicit 6 constructors, zero `BasisKind.decEq`). -/
@[inline] def basisKindIsQuotFO : BasisKind → Bool := sorry

/-- First-order check that `e` is `.sort (.succ .zero)`. -/
def isSortOneFO : Expr md → Bool := sorry

/-- First-order check that `e` is `.const k []`. -/
def isConstNilFO (k : Key md) : Expr md → Bool := sorry

/-- First-order `natIndOk`. -/
def natIndOkFO : Option (ConstantInfo md) → Bool := sorry

/-- First-order `natZeroOk`. -/
def natZeroOkFO : Option (ConstantInfo md) → Bool := sorry

/-- First-order `natSuccOk`. -/
def natSuccOkFO : Option (ConstantInfo md) → Bool := sorry

/-- First-order `stringTyOk` / `charTyOk`. -/
def simpleTypeOneOkFO : Option (ConstantInfo md) → Bool := sorry

/-- First-order check that `e` is `.sort (.succ (.param p))`. -/
def isSortSuccParamFO (p : LevelParam) : Expr md → Bool := sorry

/-- First-order check that `e` is `.bvar idx`. -/
def isBVarIdxFO (idx : Nat) : Expr md → Bool := sorry

/-- First-order check that `e` is `.app (.const listName [.param p]) (.bvar idx)`. -/
def isListParamBVarFO (p : LevelParam) (idx : Nat) : Expr md → Bool := sorry

/-- First-order `listTyOk`. -/
def listTyOkFO : Option (ConstantInfo md) → Bool := sorry

/-- First-order `listNilTyOk`. -/
def listNilTyOkFO : Option (ConstantInfo md) → Bool := sorry

/-- First-order `listConsTyOk`. -/
def listConsTyOkFO : Option (ConstantInfo md) → Bool := sorry

/-- First-order `charOfNatTyOk`. -/
def charOfNatTyOkFO : Option (ConstantInfo md) → Bool := sorry

/-- First-order `stringOfListTyOk`. -/
def stringOfListTyOkFO : Option (ConstantInfo md) → Bool := sorry

/-! ## First-order `natOp` / `divMod` specifications (zero local closures / `Key.decEq`) -/

/-- First-order `natOpDeps`. -/
def natOpDepsFO (c : Key md) : List (Key md) := sorry

/-- First-order `natOpResult`. -/
def natOpResultFO (c : Key md) (a b : Nat) : Option (Expr md) := sorry

/-- Top-level unary constant application helper (avoids local closure in `natOpEquationsFO`). -/
@[inline] def mkApp1Const (n : Key md) (a : Expr md) : Expr md := sorry

/-- Top-level binary constant application helper (avoids local closures in `natOpEquationsFO`/`divModCertStmtsFO`). -/
@[inline] def mkApp2Const (n : Key md) (a b : Expr md) : Expr md := sorry

/-- Top-level `Eq.{1} Bool a b` helper. -/
@[inline] def mkEqBoolFO (a b : Expr md) : Expr md := sorry

/-- Top-level `Eq.{1} Nat a b` helper. -/
@[inline] def mkEqNatFO (a b : Expr md) : Expr md := sorry

/-- First-order `natOpEquations` (zero local closures, zero `Key.decEq`). -/
def natOpEquationsFO (d : Nat) (c : Key md) : List (Expr md × Expr md) := sorry

/-- First-order `divModCertStmts` (zero local closures, zero `Key.decEq`). -/
def divModCertStmtsFO (c : Key md) : List (List (Expr md) × Expr md) := sorry

/-! ## First-order canonical equality (`ConstantVal.canonEq` without `canonNameMap` closure) -/

/-- First-order index lookup of `n` in `ps` starting at `idx`. -/
def canonNameIdxGo (n : LevelParam) : Nat → List LevelParam → LevelParam := sorry

/-- First-order `canonNameMap ps n` (zero closure, zero `List.findIdx?`). -/
@[inline] def canonNameIdxFO (ps : List LevelParam) (n : LevelParam) : LevelParam := sorry

/-- First-order `canonLevel (canonNameMap ps) l`. -/
def canonLevelFO (ps : List LevelParam) : Level → Level := sorry

/-- First-order lockstep canonical level-list comparison. -/
def canonLevelListEqFO (ps ps' : List LevelParam) : List Level → List Level → Bool := sorry

/-- First-order lockstep `canonExprEqFast (canonNameMap ps) (canonNameMap ps')`
(nested single-scrutinee `match`, zero `canonNameMap` closures, zero `List.map`, zero `Expr.decEq`). -/
def canonExprEqFO (ps ps' : List LevelParam) : Expr md → Expr md → Bool := sorry

/-- First-order `ConstantVal.canonEq` (zero `canonNameMap` closure). -/
def constantValCanonEqFO (cv cv' : ConstantVal md) : Bool := sorry

/-- First-order `canonRulesEqFast (canonNameMap ps) (canonNameMap ps')`. -/
def canonRulesEqFO (ps ps' : List LevelParam) :
    List (RecRule md) → List (RecRule md) → Bool := sorry

/-- First-order `ConstantInfo.canonEq` (nested single-scrutinee `match`, zero `canonNameMap`). -/
def canonInfoEqFO (a b : ConstantInfo md) : Bool := sorry

/-- First-order `canonEqList` (zero `List.map` / `ConstantInfo.canon` / `DecidableEq`). -/
def canonInfoListEqFO : List (ConstantInfo md) → List (ConstantInfo md) → Bool := sorry

/-- First-order check `xs.map (·.name) == ys.map (·.name)`. -/
def blockNamesMatchFO : List (ConstantInfo md) → List (ConstantInfo md) → Bool := sorry

/-- First-order candidate check for `basisPinHitFO`. -/
@[inline] def basisPinHitKindFO (block : List (ConstantInfo md)) (k : BasisKind) :
    Option BasisKind := sorry

/-- First-order `basisPinHit` (zero `List.find?` / `Option.filter` / `List.map` / `canonEqList`). -/
def basisPinHitFO (block : List (ConstantInfo md)) : Option BasisKind := sorry

/-- First-order `quotPinHit` (zero `List.getD` on `ConstantInfo`, zero `canonNameMap`). -/
def quotPinHitFO (k : QuotKind) (cv : ConstantVal md) : Bool := sorry

/-- First-order `ConstantInfo.canonEq (.axiomInfo cv) (quotBasis.getD 4 (.axiomInfo default))`. -/
@[inline] def quotSoundAxiomCanonEqFO (cv : ConstantVal md) : Bool := sorry

/-! ## First-order `Roles` evidence, dependency, and anchor-pin helpers -/

/-- First-order `Key.isCompilerTrustAxiom` (index compare on `Role.toIdx`, zero `_sparseCasesOn`). -/
def keyIsCompilerTrustAxiomFO : Key md → Bool := sorry

/-- First-order `Key.isCompilerTrustOpaque` (index compare on `Role.toIdx`, zero `_sparseCasesOn`). -/
def keyIsCompilerTrustOpaqueFO : Key md → Bool := sorry

/-- First-order `Key.isCompilerTrust` (index bound on `Role.toIdx`, zero `_sparseCasesOn`). -/
def keyIsCompilerTrustFO : Key md → Bool := sorry

/-- First-order `Key.isTrustCompiler` (index compare on `Role.toIdx`, zero `_sparseCasesOn`). -/
def keyIsTrustCompilerFO : Key md → Bool := sorry

/-- First-order `Key.isModelSuffix` (tag compare on `derivedTag`, zero wildcard join point). -/
def keyIsModelSuffixFO : Key md → Bool := sorry

/-- First-order `Key.isProjFnShape` (tag compare on `derivedTag`, zero wildcard join point). -/
def keyIsProjFnShapeFO : Key md → Bool := sorry

/-- First-order `opRole?` (index range test `41 ≤ r.toIdx ≤ 55`, zero `_sparseCasesOn`). -/
def opRole?FO : Key md → Option Role := sorry

/-- First-order `Evidences.of` (zero `List.find?` / `Role.decEq`). -/
def evidencesOfFO (r : Role) : Evidences md → List (Evidence (Key md × Expr md)) := sorry

/-- First-order `es.all (·.isDefeqKind true)`. -/
def allEvidenceDefeqFO : List (Evidence (Key md × Expr md)) → Bool := sorry

/-- First-order `evidenceDefeqOk` (zero closures / `DecidableEq`). -/
def evidenceDefeqOkFO (ev : Evidences md) (c : Key md) : Bool := sorry

/-- First-order `es.mapM (fun | .proof (_, v) => some v | .defeq => none)`. -/
def extractEvidenceProofsFO : List (Evidence (Key md × Expr md)) → Option (List (Expr md)) := sorry

/-- First-order `evidenceProofs` (zero `List.mapM` / `List.find?` / `DecidableEq`). -/
def evidenceProofsFO (ev : Evidences md) (c : Key md) : Option (List (Expr md)) := sorry

/-- First-order `rs.map roleKey ++ acc`. -/
def mapRoleKeyAppendFO (acc : List (Key md)) : List Role → List (Key md) := sorry

/-- First-order `(rs.flatMap Role.block).map roleKey`. -/
def rolesBlockKeysFO : List Role → List (Key md) := sorry

/-- First-order `evidenceDepKeys` (zero `List.flatMap` / `List.map` / `Key.decEq`). -/
def evidenceDepKeysFO (c : Key md) : List (Key md) := sorry

/-- First-order `rules.flatMap (fun rl => rl.rhs :: match rl.fire with | .nested _ ps => ps | _ => [])`. -/
def recRulesRefExprsFO : List (RecRule md) → List (Expr md) := sorry

/-- First-order `ConstantInfo.refExprs` (zero `List.flatMap` closure). -/
def constantInfoRefExprsFO : ConstantInfo md → List (Expr md) := sorry

/-- First-order `rules.map (·.ctor)`. -/
def recRulesRefKeysFO : List (RecRule md) → List (Key md) := sorry

/-- First-order `ConstantInfo.refKeys` (zero `List.map` / `Option.toList` closures). -/
def constantInfoRefKeysFO : ConstantInfo md → List (Key md) := sorry

/-- First-order `anchorMismatch?` (`ConstantVal.matchesPin` replaced by `constantValMatchesPinFO`). -/
def anchorMismatch?FO (cv : ConstantVal md) : Option (Key md) := sorry

/-! ## First-order `Role.evidenceAllowed` (zero `Role.spec` / `specNatOp`) -/

/-- First-order lookup of `(Role.spec r).evidenceAllowed` across all 108 roles,
dispatched on `Role.toIdx` (`0..107`) so neither `Role.spec` nor `specNatOp` nor
any 108-way `Role.casesOn` enters compiled circuits. -/
def Role.evidenceAllowedFO (r : Role) : List (Option Bool) := sorry

end Ix.Kernel
