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
def levelParamsToLevels : List LevelParam → List Level
  | [] => []
  | p :: rest => .param p :: levelParamsToLevels rest

/-- First-order `es.map Expr.fvarTypeD`. -/
def mapFvarTypeD : List (Expr md) → List (Expr md)
  | [] => []
  | e :: rest => e.fvarTypeD :: mapFvarTypeD rest

/-- First-order `cs.map (·.1.name)`. -/
def mapCtorNames : List (ConstantVal md × Nat) → List (Key md)
  | [] => []
  | c :: rest => c.1.name :: mapCtorNames rest

/-- First-order `block.map (·.name)`. -/
def mapConstNames : List (ConstantInfo md) → List (Key md)
  | [] => []
  | ci :: rest => ci.name :: mapConstNames rest

/-- First-order `block.filter isRecInfo`. -/
def filterRecs : List (ConstantInfo md) → List (ConstantInfo md)
  | [] => []
  | ci :: rest =>
    match ci with
    | .recInfo _ _ _ _ => ci :: filterRecs rest
    | .axiomInfo _ => filterRecs rest
    | .defnInfo _ _ _ => filterRecs rest
    | .thmInfo _ _ => filterRecs rest
    | .indInfo _ _ => filterRecs rest
    | .ctorInfo _ _ _ => filterRecs rest
    | .projInfo _ => filterRecs rest

/-- First-order `block.filter (!isRecInfo)`. -/
def filterNonRecs : List (ConstantInfo md) → List (ConstantInfo md)
  | [] => []
  | ci :: rest =>
    match ci with
    | .recInfo _ _ _ _ => filterNonRecs rest
    | .axiomInfo _ => ci :: filterNonRecs rest
    | .defnInfo _ _ _ => ci :: filterNonRecs rest
    | .thmInfo _ _ => ci :: filterNonRecs rest
    | .indInfo _ _ => ci :: filterNonRecs rest
    | .ctorInfo _ _ _ => ci :: filterNonRecs rest
    | .projInfo _ => ci :: filterNonRecs rest

/-- First-order `rest.all ConstantInfo.isRecInfo`. -/
def allIsRecInfo : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest => ci.isRecInfo && allIsRecInfo rest

/-- First-order twin of `recsFormSuffix`. -/
def recsFormSuffixFO : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest =>
    if ci.isRecInfo then allIsRecInfo rest
    else recsFormSuffixFO rest

/-- First-order `List.zipWith (fun x b => (x.fvarTypeD, b.2))`. -/
def zipParamBinders (xs : List (Expr md)) (bs : List (Expr md × BinderMeta)) :
    List (Expr md × BinderMeta) :=
  match xs with
  | [] => []
  | x :: xs' =>
    match bs with
    | [] => []
    | b :: bs' => (x.fvarTypeD, b.2) :: zipParamBinders xs' bs'

/-- First-order `es.map (Expr.liftLooseBVars amount cutoff)`. -/
def mapLiftLooseBVars (amount cutoff : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | e :: rest => liftLooseBVarsFO amount cutoff e :: mapLiftLooseBVars amount cutoff rest

/-- First-order `es.map (Expr.lowerBVars amount cutoff)`. -/
def mapLowerBVars (amount cutoff : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | e :: rest => e.lowerBVars amount cutoff :: mapLowerBVars amount cutoff rest

/-- First-order `es.map (structIdxAt nF o i l m)`. -/
def mapStructIdxAt (nF o i l m : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | e :: rest => structIdxAt nF o i l m e :: mapStructIdxAt nF o i l m rest

/-- First-order descending `bvar` list `[.bvar (top - 1), ..., .bvar (top - n)]` (`acc`-threaded). -/
def mkBVarDescAcc (top : Nat) : Nat → List (Expr md) → List (Expr md)
  | 0, acc => acc
  | n + 1, acc => mkBVarDescAcc top n (Expr.bvar (top - 1 - n) :: acc)

/-- First-order `(List.range n).map (fun k => Expr.bvar (n - 1 - k))`. -/
@[inline] def mkBVarDesc (n : Nat) : List (Expr md) :=
  mkBVarDescAcc n n []

/-- First-order `structUsedLater` (uses `stripPisFO` + guarded `hasLooseBVarFO`,
zero `Option.map`, zero `Std.HashMap`). -/
@[inline] def structUsedLaterFO (cty : Expr md) (nP j : Nat) : Bool :=
  match stripPisFO (nP + j + 1) cty with
  | some p => hasLooseBVarFO 0 p.2
  | none => false

/-- First-order `structFieldTeleOf` (uses `stripPisFO`). -/
@[inline] def structFieldTeleOfFO (cty : Expr md) (nP nF i : Nat) : List (Expr md × BinderMeta) :=
  match stripPisFO (nP + nF) cty with
  | some p => ((p.1.getD (nP + i) default).1.piBinders).1
  | none => []

/-- First-order `structFieldIdxOf` (uses `stripPisFO` and `getAppArgsFast`). -/
@[inline] def structFieldIdxOfFO (cty : Expr md) (nP nF i : Nat) : List (Expr md) :=
  match stripPisFO (nP + nF) cty with
  | some p => ((p.1.getD (nP + i) default).1.piBinders).2.getAppArgsFast.drop nP
  | none => []

/-- First-order `Expr.ctorTeleOk` (uses `stripPisFO`, explicit 10-ctor dispatch). -/
@[inline] def ctorTeleOkFO (ty : Expr md) (k : Nat) : Bool :=
  match stripPisFO k ty with
  | some p =>
    match p.2.getAppFn with
    | .const _ _ => true
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | none => false

/-- First-order `Expr.instPisAtLift` (single-scrutinee `List` then `Expr`). -/
def instPisAtLiftFO : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, e =>
    match e with
    | .forallE _ body _ => instPisAtLiftFO as (instantiate1LiftFO body a 0)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `openPisAtFvars` (single-scrutinee `Nat` then `Expr`). -/
def openPisAtFvarsFO : Nat → Expr md → Nat → Option (List (Expr md) × Expr md)
  | 0, e, _ => some ([], e)
  | n + 1, e, i =>
    match e with
    | .forallE dom body _ =>
      let fv : Expr md := .fvar i dom
      match openPisAtFvarsFO n (instantiate1FO body fv 0) (i + 1) with
      | some p => some (fv :: p.1, p.2)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `isEqHead` (uses `keyEqFO`, explicit single-level matches). -/
@[inline] def isEqHeadFO : Expr md → Bool
  | .const c us =>
    match us with
    | [] => false
    | _ :: rest =>
      match rest with
      | [] => keyEqFO c eqName
      | _ :: _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order `eqHeadLevel` (explicit single-level matches). -/
@[inline] def eqHeadLevelFO : Expr md → Level
  | .const _ us =>
    match us with
    | [] => .zero
    | ℓ :: rest =>
      match rest with
      | [] => ℓ
      | _ :: _ => .zero
  | .bvar _ => .zero | .fvar _ _ => .zero | .sort _ => .zero | .app _ _ => .zero
  | .lam _ _ _ => .zero | .forallE _ _ _ => .zero | .letE _ _ _ _ => .zero
  | .lit _ => .zero | .proj _ _ _ => .zero

/-- First-order `nativeCounts?` (single-level `Expr` match + `Nat.beq`). -/
def nativeCounts?FO (nPd : Nat) (cvT : ConstantVal md) (cs : List (ConstantVal md × Nat × Nat))
    (mI rP : Nat) : Option (Nat × Nat) :=
  let pb := cvT.type.piBinders
  match pb.2 with
  | .sort _ => if nPd ≤ pb.1.length then some (nPd, pb.1.length - nPd) else none
  | .bvar _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none
  | .fvar _ _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none
  | .const _ _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none
  | .app _ _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none
  | .lam _ _ _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none
  | .forallE _ _ _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none
  | .letE _ _ _ _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none
  | .lit _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none
  | .proj _ _ _ =>
    if rP < cs.length + 1 || mI < rP then none
    else if Nat.beq (rP - (cs.length + 1)) nPd then some (nPd, mI - rP) else none

/-- First-order `nativeRecLpsOk` (uses `natListEqFO`). -/
@[inline] def nativeRecLpsOkFO (p : InductiveShape md) : Bool :=
  if p.large then natListEqFO p.cvR.levelParams (p.elim :: p.cvT.levelParams)
  else natListEqFO p.cvR.levelParams p.cvT.levelParams

/-- First-order `ctors.map (·.1.name)` (zero closures). -/
def ctorNamesFO : List (ConstantVal md × Nat) → List (Key md)
  | [] => []
  | c :: rest => c.1.name :: ctorNamesFO rest

/-- First-order `nativeCapsAt` (single-level `List` match + `Nat.beq`). -/
def nativeCapsAtFO (p : InductiveShape md) (isRec : Bool) : IndCaps md :=
  match p.ctors with
  | [] => { all := [p.cvT.name], nparams := p.nP, ctors := [] }
  | c :: rest =>
    match rest with
    | [] =>
      { eta := Nat.beq p.nIdx 0 && !p.isProp && !isRec
        etaCtor := some c.1.name
        etaParams := p.nP
        etaFields := c.2
        unitlike := Nat.beq p.nIdx 0 && Nat.beq c.2 0
        unitParams := p.nP
        ruleK := Nat.beq c.2 0 && p.isProp
        sortZ := Level.zeronessOf p.resSort
        all := [p.cvT.name]
        nparams := p.nP
        ctors := [c.1.name] }
    | _ :: _ =>
      { all := [p.cvT.name], nparams := p.nP, ctors := ctorNamesFO (c :: rest) }

/-- First-order `xs.all (fun x => x.fvarTypeD.constsResolve env₀)` via `trie₀`. -/
def allFvarTypeDResolveIdx (trie₀ : FinalTrie md) : List (Expr md) → Bool
  | [] => true
  | x :: rest => constsResolveIdx trie₀ 0 x.fvarTypeD && allFvarTypeDResolveIdx trie₀ rest

/-- First-order `es.all (fun e => e.constsResolve env₀)` via `trie₀`. -/
def allExprResolveIdx (trie₀ : FinalTrie md) : List (Expr md) → Bool
  | [] => true
  | e :: rest => constsResolveIdx trie₀ 0 e && allExprResolveIdx trie₀ rest

/-- First-order `bodies.all (...)` for `checkStructProjTableFast`. -/
def allProjBodyOkIdx (lps : List LevelParam) (trie : FinalTrie md) (nP : Nat) :
    List (Expr md) → Bool
  | [] => true
  | b :: rest =>
    !hasFvarFO b && exprAllLevelParamsDefinedFO lps b && constsResolveIdx trie 0 b &&
    looseBVarsBoundedFO (nP + 1) b && allProjBodyOkIdx lps trie nP rest

/-- First-order `(List.range nF).all (fun j => (env.find? (projFnName T j)).isNone)` via `trie`. -/
def allProjFnFreeIdx (trie : FinalTrie md) (T : Key md) : Nat → Bool
  | 0 => true
  | n + 1 => allProjFnFreeIdx trie T n && (indexedFind? trie 0 (projFnName T n)).isNone

/-- First-order `Expr.recRulePlain` (zero `List.map`/`Option.map`/`List.beq` closures). -/
def recRulePlainFO (recTy : Expr md) (mI rP cnP : Nat) (cjLps : List LevelParam) : Bool :=
  decide (cnP ≤ rP) && decide (rP ≤ mI) &&
  match stripPisFO mI recTy with
  | none => false
  | some p =>
    match p.2 with
    | .forallE dom _ _ =>
      (match dom.getAppFn with
       | .const _ ls => levelListEqFO ls (levelParamsToLevels cjLps)
       | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
       | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
       | .lit _ => false | .proj _ _ _ => false) &&
      exprListEqFO (dom.getAppArgsFast.take cnP) (mkBVarDescAcc mI cnP [])
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false

/-- First-order `structPsAt o nP`. -/
@[inline] def structPsAtFO (o nP : Nat) : List (Expr md) :=
  mkBVarDescAcc (o + nP) nP []

/-- First-order `structCtorSpineAt`. -/
def structCtorSpineAtFO (C : Key md) (lps : List LevelParam) (o nP nF : Nat) : Expr md :=
  Expr.mkAppN (.const C (levelParamsToLevels lps))
    (structPsAtFO (o + nF) nP ++ mkBVarDesc nF)

/-- First-order `structFamI`. -/
def structFamIFO (T : Key md) (lps : List LevelParam) (nP nIdx e o : Nat) : Expr md :=
  Expr.mkAppN (.const T (levelParamsToLevels lps))
    (structPsAtFO (o + e + nIdx) nP ++ structPsAtFO o nIdx)

/-- First-order `structCtorResidOk`. -/
def structCtorResidOkFO (T : Key md) (lps : List LevelParam) (nP o nIdx : Nat) (cbody : Expr md) :
    Bool :=
  let args := cbody.getAppArgsFast
  exprEqFO cbody.getAppFn (.const T (levelParamsToLevels lps)) &&
  Nat.beq args.length (nP + nIdx) &&
  exprListEqFO (args.take nP) (structPsAtFO o nP)

/-- First-order `Expr.replacePisPw` (single-scrutinee `Nat` then `Expr`, zero `Option.map`). -/
def replacePisPwFO (pw : PropWhen) : Nat → Expr md → Expr md → Option (Expr md)
  | 0, _, b => some b
  | k + 1, e, b =>
    match e with
    | .forallE ty rest _ =>
      match replacePisPwFO pw k rest b with
      | some r => some (.forallE ty r { pw })
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `Expr.pisToLamsPw` (single-scrutinee `Nat` then `Expr`, zero `Option.map`). -/
def pisToLamsPwFO (pw : PropWhen) : Nat → Expr md → Expr md → Option (Expr md)
  | 0, _, b => some b
  | k + 1, e, b =>
    match e with
    | .forallE ty rest _ =>
      match pisToLamsPwFO pw k rest b with
      | some r => some (.lam ty r { pw })
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `structMotiveTyI`. -/
def structMotiveTyIFO (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ℓ : Level) (itele : Expr md) : Option (Expr md) :=
  replacePisPwFO .never nIdx itele
    (.forallE (structFamIFO T lps nP nIdx 0 0) (.sort ℓ) { pw := .never })

/-- First-order `structRecPrefixAt`. -/
def structRecPrefixAtFO (nP n nF e : Nat) : List (Expr md) :=
  structPsAtFO (e + nF + n + 1) nP ++ [Expr.bvar (e + nF + n)] ++
    mkBVarDescAcc (e + nF + n) n []

/-- First-order inner fold of `structProjGuards`. -/
def structProjGuardFold (cty : Expr md) (nP : Nat) (sorts : List Level) (base : Level) :
    Nat → Level
  | 0 => base
  | j + 1 =>
    let acc := structProjGuardFold cty nP sorts base j
    if structUsedLaterFO cty nP j then .max acc (sorts.getD j .zero) else acc

/-- First-order outer accumulator of `structProjGuards`. -/
def structProjGuardsAcc (cty : Expr md) (nP : Nat) (sorts : List Level) :
    Nat → List Level → List Level
  | 0, acc => acc
  | i + 1, acc =>
    structProjGuardsAcc cty nP sorts i
      (structProjGuardFold cty nP sorts (sorts.getD i .zero) i :: acc)

/-- First-order `structProjGuards`. -/
def structProjGuardsFO (cty : Expr md) (nP nF : Nat) (sorts : List Level) : List Level :=
  structProjGuardsAcc cty nP sorts nF []

/-- First-order `structProjBodiesGo` (single-scrutinee `Nat` then `Expr`). -/
def structProjBodiesGoFO (T : Key md) : Nat → Nat → Expr md → Option (List (Expr md))
  | 0, _, _ => some []
  | k + 1, i, e =>
    match e with
    | .forallE fdom body _ =>
      match structProjBodiesGoFO T k (i + 1) (instantiate1LiftFO body (structProjArgP T i) 0) with
      | some rest => some (fdom :: rest)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `structProjBodies` (zero `List.map`/`Option.map`). -/
def structProjBodiesFO (T : Key md) (nP nF : Nat) (cty : Expr md) : Option (Array (Expr md)) :=
  match instPisAtLiftFO (mkBVarDescAcc (nP + 1) nP []) cty with
  | some r =>
    match structProjBodiesGoFO T nF 0 r with
    | some bs => some bs.toArray
    | none => none
  | none => none

/-- First-order `es.all (fun a => !a.mentionsConst T)`. -/
def allNoMentionsConst (T : Key md) : List (Expr md) → Bool
  | [] => true
  | a :: rest => !exprMentionsConstFO T a && allNoMentionsConst T rest

/-- First-order `recFamOk`. -/
def recFamOkFO (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat) (e : Expr md) : Bool :=
  let args := e.getAppArgsFast
  exprEqFO e.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
  Nat.beq args.length (nP + nIdx) &&
  exprListEqFO (args.take nP) (structPsAtFO o nP) &&
  allNoMentionsConst T (args.drop nP)

/-- Non-`∀` leaf classification helper for `recPositivityFO` (zero wildcard join point). -/
@[inline] def recPositivityLeafFO (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat)
    (e : Expr md) (k : Nat) : RecFieldKind :=
  if !exprMentionsConstFO T e then .ordinary
  else if exprEqFO e.getAppFn (Expr.const T (levelParamsToLevels lps)) then
    let args := e.getAppArgsFast
    if Nat.beq args.length (nP + nIdx) && exprListEqFO (args.take nP) (structPsAtFO (o + k) nP) then
      if recFamOkFO T lps nP nIdx (o + k) e then
        if Nat.beq k 0 then .recursive else .reflexive
      else .negative
    else .negative
  else
    match e.getAppFn with
    | .const T' _ => if keyEqFO T' T then .negative else .unsupported
    | .bvar _ => .unsupported | .fvar _ _ => .unsupported | .sort _ => .unsupported
    | .app _ _ => .unsupported | .lam _ _ _ => .unsupported | .forallE _ _ _ => .unsupported
    | .letE _ _ _ _ => .unsupported | .lit _ => .unsupported | .proj _ _ _ => .unsupported

/-- First-order `recPositivity` (explicit 10-ctor `Expr` dispatch, zero wildcard join point). -/
def recPositivityFO (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat) :
    Expr md → Nat → RecFieldKind
  | .forallE dom body _, k =>
    if exprMentionsConstFO T dom then .negative else recPositivityFO T lps nP nIdx o body (k + 1)
  | e@(.bvar _), k => recPositivityLeafFO T lps nP nIdx o e k
  | e@(.fvar _ _), k => recPositivityLeafFO T lps nP nIdx o e k
  | e@(.sort _), k => recPositivityLeafFO T lps nP nIdx o e k
  | e@(.const _ _), k => recPositivityLeafFO T lps nP nIdx o e k
  | e@(.app _ _), k => recPositivityLeafFO T lps nP nIdx o e k
  | e@(.lam _ _ _), k => recPositivityLeafFO T lps nP nIdx o e k
  | e@(.letE _ _ _ _), k => recPositivityLeafFO T lps nP nIdx o e k
  | e@(.lit _), k => recPositivityLeafFO T lps nP nIdx o e k
  | e@(.proj _ _ _), k => recPositivityLeafFO T lps nP nIdx o e k

/-- First-order `recFieldKind`. -/
def recFieldKindFO (T : Key md) (lps : List LevelParam) (nP nIdx o : Nat) (dom : Expr md) :
    RecFieldKind :=
  if exprMentionsConstFO T dom then recPositivityFO T lps nP nIdx o dom 0 else .ordinary

/-- First-order accumulator for `recCtorKinds`. -/
def recCtorKindsAcc (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr md) (cbs : List (Expr md × BinderMeta)) :
    Nat → List RecFieldKind → List RecFieldKind
  | 0, acc => acc
  | i + 1, acc =>
    let k := match recFieldKindFO T lps nP nIdx i (cbs.getD (nP + i) default).1 with
      | .recursive => if structUsedLaterFO cty nP i then .unsupported else .recursive
      | .reflexive => if structUsedLaterFO cty nP i then .unsupported else .reflexive
      | .ordinary => .ordinary
      | .negative => .negative
      | .unsupported => .unsupported
    recCtorKindsAcc T lps nP nIdx cty cbs i (k :: acc)

/-- First-order `ks.map (fun _ => .negative)`. -/
def negateKindList : List RecFieldKind → List RecFieldKind
  | [] => []
  | _ :: rest => .negative :: negateKindList rest

/-- First-order `recCtorKinds`. -/
def recCtorKindsFO (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (c : ConstantVal md × Nat) : Option (List RecFieldKind) :=
  match stripPisFO (nP + c.2) c.1.type with
  | some p =>
    let ks := recCtorKindsAcc T lps nP nIdx c.1.type p.1 c.2 []
    if allNoMentionsConst T (p.2.getAppArgsFast.drop nP) then some ks
    else some (negateKindList ks)
  | none => none

/-- First-order accumulator for `recIdxOf`. -/
def recIdxOfAcc (ks : List RecFieldKind) : Nat → List Nat → List Nat
  | 0, acc => acc
  | i + 1, acc =>
    let acc' :=
      match ks.getD i .ordinary with
      | .recursive => i :: acc
      | .reflexive => i :: acc
      | .ordinary => acc
      | .negative => acc
      | .unsupported => acc
    recIdxOfAcc ks i acc'

/-- First-order `recIdxOf`. -/
def recIdxOfFO (ks : List RecFieldKind) : List Nat :=
  recIdxOfAcc ks ks.length []

/-- Direct structural `Expr.mentionsFvar` (zero `fvarLeaves` allocation, zero `List.any`). -/
def mentionsFvarFO (q : Nat) : Expr md → Bool
  | .bvar _ => false
  | .sort _ => false
  | .const _ _ => false
  | .lit _ => false
  | .fvar idx ty => Nat.beq idx q || mentionsFvarFO q ty
  | .app f a => mentionsFvarFO q f || mentionsFvarFO q a
  | .lam ty b _ => mentionsFvarFO q ty || mentionsFvarFO q b
  | .forallE ty b _ => mentionsFvarFO q ty || mentionsFvarFO q b
  | .letE t v b _ => mentionsFvarFO q t || mentionsFvarFO q v || mentionsFvarFO q b
  | .proj _ _ e => mentionsFvarFO q e

/-- First-order `ys.any (fun y => y.fvarTypeD.mentionsFvar q)`. -/
def anyFvarTypeDMentionsFvar (q : Nat) : List (Expr md) → Bool
  | [] => false
  | y :: rest => mentionsFvarFO q y.fvarTypeD || anyFvarTypeDMentionsFvar q rest

/-- First-order indexed `Expr.constsResolveShallow`. -/
@[inline] def constsResolveShallowIdx (trie : FinalTrie md) (e : Expr md) : Bool :=
  constsResolveIdx trie 0 (Expr.eraseFvarTypes e)

/-- First-order `es.all (fun e => e.constsResolveShallow env₀)` via `trie`. -/
def allExprResolveShallowIdx (trie : FinalTrie md) : List (Expr md) → Bool
  | [] => true
  | e :: rest => constsResolveShallowIdx trie e && allExprResolveShallowIdx trie rest

/-- First-order `as.all (fun a => a.fvarTypeD.constsResolveShallow env₀)` via `trie`. -/
def allFvarTypeDResolveShallowIdx (trie : FinalTrie md) : List (Expr md) → Bool
  | [] => true
  | a :: rest => constsResolveShallowIdx trie a.fvarTypeD && allFvarTypeDResolveShallowIdx trie rest

/-- First-order indexed field loop of `nativeOpenedOk`. -/
def nativeOpenedFieldsOkIdx (trie₀ : FinalTrie md) (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (fvsP xFvs : List (Expr md)) (xrest : Expr md)
    (ks : List RecFieldKind) : Nat → Bool
  | 0 => true
  | i + 1 =>
    nativeOpenedFieldsOkIdx trie₀ T lps nP nIdx fvsP xFvs xrest ks i &&
    match xFvs[i]? with
    | none => false
    | some x =>
      match ks.getD i .ordinary with
      | .ordinary => constsResolveShallowIdx trie₀ x.fvarTypeD
      | .recursive =>
        let xArgs := x.fvarTypeD.getAppArgsFast
        exprEqFO x.fvarTypeD.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
        exprListEqFO (xArgs.take nP) fvsP &&
        Nat.beq xArgs.length (nP + nIdx) &&
        allExprResolveShallowIdx trie₀ (xArgs.drop nP) &&
        !anyFvarTypeDMentionsFvar (nP + i) (xFvs.drop (i + 1)) &&
        !mentionsFvarFO (nP + i) xrest
      | .reflexive =>
        match openPisAtFvarsFO (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
        | some p =>
          let afvs := p.1
          let body := p.2
          let bArgs := body.getAppArgsFast
          !Nat.beq afvs.length 0 &&
          allFvarTypeDResolveShallowIdx trie₀ afvs &&
          exprEqFO body.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
          exprListEqFO (bArgs.take nP) fvsP &&
          Nat.beq bArgs.length (nP + nIdx) &&
          allExprResolveShallowIdx trie₀ (bArgs.drop nP) &&
          !anyFvarTypeDMentionsFvar (nP + i) (xFvs.drop (i + 1)) &&
          !mentionsFvarFO (nP + i) xrest
        | none => false
      | .negative => false
      | .unsupported => false

/-- First-order indexed `nativeOpenedOk`. -/
def nativeOpenedOkIdx (trie₀ : FinalTrie md) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr md) (nF : Nat) (ks : List RecFieldKind) : Bool :=
  match openPisAtFvarsFO nP cty 0 with
  | some p =>
    match openPisAtFvarsFO nF p.2 nP with
    | some q =>
      allExprResolveShallowIdx trie₀ (q.2.getAppArgsFast.drop nP) &&
      nativeOpenedFieldsOkIdx trie₀ T lps nP nIdx p.1 q.1 q.2 ks nF
    | none => false
  | none => false

/-- First-order indexed loop of `nativeFieldsOk`. -/
def nativeFieldsOkAtIdx (trie₀ : FinalTrie md) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) : Nat → Bool
  | 0 => true
  | j + 1 =>
    nativeFieldsOkAtIdx trie₀ T lps nP nIdx ctorsA kinds j &&
    match ctorsA[j]? with
    | none => false
    | some cA =>
      match kinds[j]? with
      | none => false
      | some ks =>
        Nat.beq ks.length cA.2 && nativeOpenedOkIdx trie₀ T lps nP nIdx cA.1.type cA.2 ks

/-- First-order indexed `nativeFieldsOk`. -/
def nativeFieldsOkIdx (trie₀ : FinalTrie md) (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) : Bool :=
  Nat.beq ctorsA.length kinds.length &&
  nativeFieldsOkAtIdx trie₀ T lps nP nIdx ctorsA kinds ctorsA.length

/-- First-order `ks.any (fun k => k == .recursive || k == .reflexive)`. -/
def kindListIsRec : List RecFieldKind → Bool
  | [] => false
  | k :: rest =>
    match k with
    | .recursive => true
    | .reflexive => true
    | .ordinary => kindListIsRec rest
    | .negative => kindListIsRec rest
    | .unsupported => kindListIsRec rest

/-- First-order `nativeIsRec`. -/
def nativeIsRecFO : List (List RecFieldKind) → Bool
  | [] => false
  | ks :: rest => kindListIsRec ks || nativeIsRecFO rest

/-- First-order `nativeCaps`. -/
@[inline] def nativeCapsFO (p : NativeParts md) : IndCaps md :=
  nativeCapsAtFO p.toInductiveShape (nativeIsRecFO p.kinds)

/-- First-order `bs.any (fun b => b.1.mentionsConst T)`. -/
def bindersAnyMentionsConst (T : Key md) : List (Expr md × BinderMeta) → Bool
  | [] => false
  | b :: rest => exprMentionsConstFO T b.1 || bindersAnyMentionsConst T rest

/-- First-order `nativeRawRec`. -/
def nativeRawRecFO (p : NativeParts md) : Bool :=
  match p.ctors with
  | [] => false
  | c :: rest =>
    match rest with
    | [] =>
      match stripPisFO (p.nP + c.2) c.1.type with
      | some q => bindersAnyMentionsConst p.cvT.name (q.1.drop p.nP)
      | none => false
    | _ :: _ => false

/-- First-order loop of `nativeRecPinOk`. -/
def nativeRecPinOkAtFO (rules : List (RecRule md)) (cs : List (ConstantVal md × Nat × Nat)) :
    Nat → Bool
  | 0 => true
  | j + 1 =>
    nativeRecPinOkAtFO rules cs j &&
    match rules[j]? with
    | none => false
    | some rule =>
      match cs[j]? with
      | none => false
      | some c => keyEqFO rule.ctor c.1.name && Nat.beq rule.nfields c.2.2

/-- First-order `sumSplit` (single-level `List` then `ConstantInfo`, zero `Option.map`). -/
def sumSplitFO : List (ConstantInfo md) →
    Option (List (ConstantVal md × Nat × Nat) × ConstantVal md × Nat × Nat × List (RecRule md))
  | [] => none
  | ci :: rest =>
    match ci with
    | .recInfo cvR mI rP rules =>
      match rest with
      | [] => some ([], cvR, mI, rP, rules)
      | _ :: _ => none
    | .ctorInfo cvC nP nF =>
      match sumSplitFO rest with
      | some q => some ((cvC, nP, nF) :: q.1, q.2)
      | none => none
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .indInfo _ _ => none | .projInfo _ => none

/-- First-order `nativeRecPinOk`. -/
def nativeRecPinOkFO (p : InductiveShape md) (block : List (ConstantInfo md)) : Bool :=
  match block with
  | [] => false
  | ci :: rest =>
    match ci with
    | .indInfo _ _ =>
      match sumSplitFO rest with
      | some (cs, _, mI, rP, rules) =>
        Nat.beq rP (p.nP + 1 + p.ctors.length) &&
        Nat.beq mI (p.nP + 1 + p.ctors.length + p.nIdx) &&
        Nat.beq rules.length p.ctors.length &&
        nativeRecPinOkAtFO rules cs p.ctors.length
      | none => false
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- First-order `cs.all (...)` in `nativeShape?`. -/
def allShapeCtorsOk (nP : Nat) (lps : List LevelParam) :
    List (ConstantVal md × Nat × Nat) → Bool
  | [] => true
  | c :: rest =>
    Nat.beq c.2.1 nP && natListEqFO c.1.levelParams lps &&
    !keyListContainsFO reservedBasisNames c.1.name &&
    allShapeCtorsOk nP lps rest

/-- First-order `cs.map (fun c => (c.1, c.2.2))`. -/
def mapShapeCtors : List (ConstantVal md × Nat × Nat) → List (ConstantVal md × Nat)
  | [] => []
  | c :: rest => (c.1, c.2.2) :: mapShapeCtors rest

/-- First-order `rules.map (·.rhs)`. -/
def mapRuleRhss : List (RecRule md) → List (Expr md)
  | [] => []
  | r :: rest => r.rhs :: mapRuleRhss rest

/-- First-order `nativeShape?`. -/
def nativeShape?FO (nPd : Nat) (block : List (ConstantInfo md)) : Option (InductiveShape md) :=
  match block with
  | [] => none
  | ci :: rest =>
    match ci with
    | .indInfo cvT _ =>
      match sumSplitFO rest with
      | none => none
      | some (cs, cvR, mI, rP, rules) =>
        let T := cvT.name
        let lps := cvT.levelParams
        match nativeCounts?FO nPd cvT cs mI rP with
        | none => none
        | some (nP, nIdx) =>
          if !keyListContainsFO reservedBasisNames T &&
              !keyListContainsFO reservedBasisNames cvR.name &&
              allShapeCtorsOk nP lps cs then
            let s : Level :=
              match stripPisFO (nP + nIdx) cvT.type with
              | none => .zero
              | some q =>
                match q.2 with
                | .sort s => s
                | .bvar _ => .zero | .fvar _ _ => .zero | .const _ _ => .zero
                | .app _ _ => .zero | .lam _ _ _ => .zero | .forallE _ _ _ => .zero
                | .letE _ _ _ _ => .zero | .lit _ => .zero | .proj _ _ _ => .zero
            let isProp := levelIsZeroFO s
            let ctors := mapShapeCtors cs
            let rhss := mapRuleRhss rules
            let large? : Option LevelParam :=
              match cvR.levelParams with
              | elim :: relps =>
                if natListEqFO relps lps && !natListContainsFO lps elim then some elim else none
              | [] => none
            match large? with
            | some elim => some ⟨cvT, ctors, nP, nIdx, cvR, elim, s, rhss, true, isProp⟩
            | none => some ⟨cvT, ctors, nP, nIdx, cvR, 0, s, rhss, false, isProp⟩
          else none
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-- First-order `nativeParts?` (zero `List.map`/`List.all`/`Option.map`). -/
def nativeParts?FO (nPd : Nat) (block : List (ConstantInfo md)) : Option (NativeParts md) :=
  match nativeShape?FO nPd block with
  | some p => some ⟨p, [], nativeRecPinOkFO p block⟩
  | none => none

/-- First-order `ctorsA.mapM (recCtorKinds T lps nP nIdx)`. -/
def mapRecCtorKinds (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) :
    List (ConstantVal md × Nat) → Option (List (List RecFieldKind))
  | [] => some []
  | c :: rest =>
    match recCtorKindsFO T lps nP nIdx c with
    | none => none
    | some ks =>
      match mapRecCtorKinds T lps nP nIdx rest with
      | none => none
      | some kss => some (ks :: kss)

/-- First-order `ks.any (· == .negative)`. -/
def kindListAnyNeg : List RecFieldKind → Bool
  | [] => false
  | k :: rest =>
    match k with
    | .negative => true
    | .ordinary => kindListAnyNeg rest
    | .recursive => kindListAnyNeg rest
    | .reflexive => kindListAnyNeg rest
    | .unsupported => kindListAnyNeg rest

/-- First-order `kinds.any (fun ks => ks.any (· == .negative))`. -/
def kindsAnyNeg : List (List RecFieldKind) → Bool
  | [] => false
  | ks :: rest => kindListAnyNeg ks || kindsAnyNeg rest

/-- First-order `ks.any (· == .unsupported)`. -/
def kindListAnyUnsup : List RecFieldKind → Bool
  | [] => false
  | k :: rest =>
    match k with
    | .unsupported => true
    | .ordinary => kindListAnyUnsup rest
    | .recursive => kindListAnyUnsup rest
    | .reflexive => kindListAnyUnsup rest
    | .negative => kindListAnyUnsup rest

/-- First-order `kinds.any (fun ks => ks.any (· == .unsupported))`. -/
def kindsAnyUnsup : List (List RecFieldKind) → Bool
  | [] => false
  | ks :: rest => kindListAnyUnsup ks || kindsAnyUnsup rest

/-- First-order `ctorsA.all (fun c => Expr.recRulePlain recTy mI rP nP c.1.levelParams)`. -/
def allRecRulePlain (recTy : Expr md) (mI rP nP : Nat) : List (ConstantVal md × Nat) → Bool
  | [] => true
  | c :: rest =>
    recRulePlainFO recTy mI rP nP c.1.levelParams && allRecRulePlain recTy mI rP nP rest

/-- First-order `nativeCtors4`. -/
def nativeCtors4FO (cs : List (ConstantVal md × Nat)) (kss : List (List RecFieldKind)) :
    List (Key md × Nat × Expr md × List Nat) :=
  match cs with
  | [] => []
  | cA :: cs' =>
    match kss with
    | [] => []
    | ks :: kss' => (cA.1.name, cA.2, cA.1.type, recIdxOfFO ks) :: nativeCtors4FO cs' kss'

/-- First-order indexed twin of `recRuleKOf`. -/
def recRuleKOfIdx (trie : FinalTrie md) (ctor : Key md) : Bool :=
  match indexedFind? trie 0 ctor with
  | none => false
  | some ci =>
    match ci with
    | .ctorInfo cvj _ cnF =>
      match (cvj.type.piResult).getAppFn with
      | .const T _ =>
        match indexedFind? trie 0 T with
        | none => false
        | some ciT =>
          match ciT with
          | .indInfo _ caps => caps.ruleK && Nat.beq cnF 0
          | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
          | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
      | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
      | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
      | .lit _ => false | .proj _ _ _ => false
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- First-order indexed twin of `recRuleEtaOf`. -/
def recRuleEtaOfIdx (trie : FinalTrie md) (recName ctor : Key md) : Bool :=
  match indexedFind? trie 0 ctor with
  | none => false
  | some ci =>
    match ci with
    | .ctorInfo cvj _ _ =>
      match (cvj.type.piResult).getAppFn with
      | .const T _ =>
        match indexedFind? trie 0 T with
        | none => false
        | some ciT =>
          match ciT with
          | .indInfo cvT caps =>
            caps.eta && optKeyEqFO caps.etaCtor (some ctor) && !keyIsProjFnShapeFO recName &&
              natListEqFO cvj.levelParams cvT.levelParams
          | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
          | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
      | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
      | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
      | .lit _ => false | .proj _ _ _ => false
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- First-order indexed twin of `recRuleBits`. -/
def recRuleBitsIdx (trie : FinalTrie md) (recName : Key md) (rl : RecRule md) : RecRule md :=
  { rl with k := recRuleKOfIdx trie rl.ctor,
            eta := recRuleEtaOfIdx trie recName rl.ctor }

/-- First-order indexed twin of `sumRules`. -/
def sumRulesIdx (trie : FinalTrie md) (recName : Key md)
    (nP mI rP : Nat) (recTy : Expr md)
    (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)) : List (RecRule md) :=
  match cs with
  | [] => []
  | c :: cs' =>
    match rhss with
    | [] => []
    | rhs :: rhss' =>
      recRuleBitsIdx trie recName
        { ctor := c.1.name, nfields := c.2, ctorParams := nP,
          fire := if recRulePlainFO recTy mI rP nP c.1.levelParams then .plain else .inert,
          rhs := rhs, paramsBlind := true }
        :: sumRulesIdx trie recName nP mI rP recTy cs' rhss'

/-- First-order indexed twin of `Env.findCV?`. -/
def findCVIdx (trie : FinalTrie md) (n : Key md) : Option (ConstantVal md) :=
  match indexedFind? trie 0 n with
  | some ci => some ci.toConstantVal
  | none => none

/-- First-order block-local key renaming (`fun n => if blockNames.contains n then auxKey n .model else n`). -/
@[inline] def renameKeyBlock (blockNames : List (Key md)) (n : Key md) : Key md :=
  if keyListContainsFO blockNames n then auxKey n .model else n

/-- First-order `Expr.renameConsts (renameKeyBlock blockNames)`. -/
def renameConstsBlock (blockNames : List (Key md)) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (renameConstsBlock blockNames ty)
  | .sort u => .sort u
  | .const n us => .const (renameKeyBlock blockNames n) us
  | .app a b => .app (renameConstsBlock blockNames a) (renameConstsBlock blockNames b)
  | .lam ty body m => .lam (renameConstsBlock blockNames ty) (renameConstsBlock blockNames body) m
  | .forallE ty body m =>
    .forallE (renameConstsBlock blockNames ty) (renameConstsBlock blockNames body) m
  | .letE ty v body lmeta =>
    .letE (renameConstsBlock blockNames ty) (renameConstsBlock blockNames v)
      (renameConstsBlock blockNames body) lmeta
  | .lit l => .lit l
  | .proj s i e => .proj s i (renameConstsBlock blockNames e)

/-- First-order `pins.map (fun p => Expr.instSpine vals top (p.renameConsts (renameKeyBlock blockNames)))`. -/
def mapInstSpineBlock (blockNames : List (Key md)) (vals : List (Expr md)) (top : Nat) :
    List (Expr md) → List (Expr md)
  | [] => []
  | p :: rest =>
    instSpineFO vals top (renameConstsBlock blockNames p) ::
      mapInstSpineBlock blockNames vals top rest

/-- First-order `pins.map (fun p => Expr.instSpine vals top p)`. -/
def mapInstSpinePlain (vals : List (Expr md)) (top : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | p :: rest => instSpineFO vals top p :: mapInstSpinePlain vals top rest

/-! ## First-order `NativeParts` recursor/rule generators (zero `List.map`/`Option.bind` closures) -/

/-- First-order accumulator for `structTeleAt`. -/
def structTeleAtAcc (nF o i l : Nat) (pw : PropWhen) (tele : List (Expr md × BinderMeta)) :
    Nat → List (Expr md × BinderMeta) → List (Expr md × BinderMeta)
  | 0, acc => acc
  | k + 1, acc =>
    let b := tele.getD k default
    structTeleAtAcc nF o i l pw tele k ((structIdxAt nF o i l k b.1, { pw }) :: acc)

/-- First-order twin of `structTeleAt`. -/
def structTeleAtFast (nF o i l : Nat) (pw : PropWhen) (tele : List (Expr md × BinderMeta)) :
    List (Expr md × BinderMeta) :=
  structTeleAtAcc nF o i l pw tele tele.length []

/-- First-order twin of `structIhApp`. -/
def structIhAppFast (recC : Key md) (rlvls : List Level) (pw : PropWhen) (nP n nF i : Nat)
    (tele : List (Expr md × BinderMeta)) (idx : List (Expr md)) : Expr md :=
  let m := tele.length
  Expr.mkLamsOf (structTeleAtFast nF (n + 1) i 0 pw tele)
    (Expr.mkAppN (.const recC rlvls)
      (structRecPrefixAtFO nP n nF m ++ mapStructIdxAt nF (n + 1) i 0 m idx ++
        [Expr.mkAppN (.bvar (nF - 1 - i + m)) (mkBVarDesc m)]))

/-- First-order `recIdx.map (fun i => structIhApp ... (structFieldTeleOf ...) (structFieldIdxOf ...))`. -/
def mapStructIhAppsFast (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n nF : Nat) (cty : Expr md) : List Nat → List (Expr md)
  | [] => []
  | i :: rest =>
    structIhAppFast recC rlvls pw nP n nF i
      (structFieldTeleOfFO cty nP nF i) (structFieldIdxOfFO cty nP nF i) ::
      mapStructIhAppsFast recC rlvls pw nP n nF cty rest

/-- First-order twin of `structRuleBodyR` at constructor type `cty`. -/
def structRuleBodyRFast (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n nF j : Nat) (recIdx : List Nat) (cty : Expr md) : Expr md :=
  Expr.mkAppN (.bvar (nF + n - 1 - j))
    (mkBVarDesc nF ++ mapStructIhAppsFast recC rlvls pw nP n nF cty recIdx)

/-- First-order twin of `structIhPis` at constructor type `cty`. -/
def structIhPisFast (nF o : Nat) (pw : PropWhen) (cty : Expr md) (nP : Nat) :
    List Nat → Nat → Expr md → Expr md
  | [], _, body => body
  | i :: is, l, body =>
    let tele := structFieldTeleOfFO cty nP nF i
    let m := tele.length
    .forallE
      (Expr.mkPisOf (structTeleAtFast nF o i l pw tele)
        (Expr.mkAppN (.bvar (nF + o - 1 + l + m))
          (mapStructIdxAt nF o i l m (structFieldIdxOfFO cty nP nF i) ++
            [Expr.mkAppN (.bvar (nF - 1 - i + l + m)) (mkBVarDesc m)])))
      (structIhPisFast nF o pw cty nP is (l + 1) body) { pw }

/-- First-order twin of `structMinorTyR`. -/
def structMinorTyRFast (C : Key md) (lps : List LevelParam) (nP nF o : Nat) (pw : PropWhen)
    (cty : Expr md) (recIdx : List Nat) : Option (Expr md) :=
  match stripPisFO nP cty with
  | none => none
  | some q =>
    match stripPisFO nF q.2 with
    | none => none
    | some r =>
      replacePisPwFO pw nF (liftLooseBVarsFO o 0 q.2)
        (structIhPisFast nF o pw cty nP recIdx 0
          (liftLooseBVarsFO recIdx.length 0 (Expr.mkAppN (.bvar (nF + o - 1))
            (mapLiftLooseBVars o nF (r.2.getAppArgsFast.drop nP) ++
              [structCtorSpineAtFO C lps o nP nF]))))

/-- First-order twin of `structMinorsPisR`. -/
def structMinorsPisRFast (lps : List LevelParam) (nP : Nat) (pw : PropWhen) :
    List (Key md × Nat × Expr md × List Nat) → Nat → Expr md → Option (Expr md)
  | [], _, body => some body
  | (C, nF, cty, recIdx) :: cs, o, body =>
    match structMinorTyRFast C lps nP nF o pw cty recIdx with
    | none => none
    | some mty =>
      match structMinorsPisRFast lps nP pw cs (o + 1) body with
      | none => none
      | some rest => some (.forallE mty rest { pw })

/-- First-order twin of `structMinorsLamsR`. -/
def structMinorsLamsRFast (lps : List LevelParam) (nP : Nat) (pw : PropWhen) :
    List (Key md × Nat × Expr md × List Nat) → Nat → Expr md → Option (Expr md)
  | [], _, body => some body
  | (C, nF, cty, recIdx) :: cs, o, body =>
    match structMinorTyRFast C lps nP nF o pw cty recIdx with
    | none => none
    | some mty =>
      match structMinorsLamsRFast lps nP pw cs (o + 1) body with
      | none => none
      | some rest => some (.lam mty rest { pw })

/-- First-order twin of `structRecTyR`. -/
def structRecTyRFast (T : Key md) (lps : List LevelParam) (elim : LevelParam) (large : Bool)
    (nP nIdx : Nat) (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat)) :
    Option (Expr md) :=
  let ℓ := structElimLevel elim large
  let pw := Level.zeronessOf ℓ
  let n := ctors.length
  match stripPisFO nP tty with
  | none => none
  | some q =>
    match structMotiveTyIFO T lps nP nIdx ℓ q.2 with
    | none => none
    | some motiveTy =>
      match replacePisPwFO pw nIdx (liftLooseBVarsFO (n + 1) 0 q.2)
          (.forallE (structFamIFO T lps nP nIdx (n + 1) 0)
            (Expr.mkAppN (.bvar (nIdx + n + 1)) (structPsAtFO 1 nIdx ++ [.bvar 0]))
            { pw }) with
      | none => none
      | some major =>
        match structMinorsPisRFast lps nP pw ctors 1 major with
        | none => none
        | some minors =>
          replacePisPwFO pw nP tty (.forallE motiveTy minors { pw })

/-- First-order twin of `structRecRhsR`. -/
def structRecRhsRFast (T : Key md) (lps : List LevelParam) (elim : LevelParam) (large : Bool)
    (nP nIdx : Nat) (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) (j : Nat) : Option (Expr md) :=
  let ℓ := structElimLevel elim large
  let pw := Level.zeronessOf ℓ
  let n := ctors.length
  match ctors[j]? with
  | none => none
  | some (_, nF, cty, recIdx) =>
    match stripPisFO nP tty with
    | none => none
    | some tq =>
      match structMotiveTyIFO T lps nP nIdx ℓ tq.2 with
      | none => none
      | some motiveTy =>
        match stripPisFO nP cty with
        | none => none
        | some q =>
          match pisToLamsPwFO pw nF (liftLooseBVarsFO (n + 1) 0 q.2)
              (structRuleBodyRFast recC rlvls pw nP n nF j recIdx cty) with
          | none => none
          | some inner =>
            match structMinorsLamsRFast lps nP pw ctors 1 inner with
            | none => none
            | some minors =>
              pisToLamsPwFO pw nP tty (.lam motiveTy minors { pw })

/-- First-order binder-type prefix comparison for `nativeRulePrefixOkFast`. -/
def binderDomsResetEqAt (rbs tbs : List (Expr md × BinderMeta)) (rOff : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    binderDomsResetEqAt rbs tbs rOff i &&
    match rbs[rOff + i]? with
    | none => false
    | some b =>
      match tbs[i]? with
      | none => false
      | some t => exprEqFO (Expr.resetMeta b.1) (Expr.resetMeta t.1)

/-- First-order twin of `nativeRulePrefixOk`. -/
def nativeRulePrefixOkFast (recTy : Expr md) (nP n j nF : Nat) (rhs : Expr md) : Bool :=
  match stripLamsFO (nP + 1 + n + nF) rhs with
  | none => false
  | some rp =>
    match stripPisFO (nP + 1 + n) recTy with
    | none => false
    | some tp =>
      binderDomsResetEqAt rp.1 tp.1 0 (nP + 1 + n) &&
      match tp.1[nP + 1 + j]? with
      | some mty =>
        match stripPisFO nF (liftLooseBVarsFO (n - j) 0 mty.1) with
        | some fp => binderDomsResetEqAt rp.1 fp.1 (nP + 1 + n) nF
        | none => false
      | none => false

/-- First-order loop for `nativeRulesOkFast`. -/
def nativeRulesOkAtFast (recC : Key md) (rlvls : List Level) (pw : PropWhen) (nP n : Nat)
    (cs : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) (rhss : List (Expr md))
    (recTy : Expr md) : Nat → Bool
  | 0 => true
  | j + 1 =>
    nativeRulesOkAtFast recC rlvls pw nP n cs kinds rhss recTy j &&
    match rhss[j]? with
    | none => false
    | some rhs =>
      match cs[j]? with
      | none => false
      | some cA =>
        match kinds[j]? with
        | none => false
        | some ks =>
          Nat.beq ks.length cA.2 &&
          (match stripLamsFO (nP + 1 + n + cA.2) rhs with
           | some rp =>
             exprEqFO rp.2
               (Expr.resetMeta (structRuleBodyRFast recC rlvls pw nP n cA.2 j (recIdxOfFO ks) cA.1.type))
           | none => false) &&
          nativeRulePrefixOkFast recTy nP n j cA.2 rhs

/-- First-order twin of `nativeRulesOk`. -/
def nativeRulesOkFast (recC : Key md) (rlvls : List Level) (pw : PropWhen) (nP n : Nat)
    (cs : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) (rhss : List (Expr md))
    (recTy : Expr md) : Bool :=
  Nat.beq rhss.length n && Nat.beq kinds.length n &&
  nativeRulesOkAtFast recC rlvls pw nP n cs kinds rhss recTy n

/-- First-order `pins.all (fun p => !p.hasFvar && ...)` for `nestedRuleShapeFast`. -/
def allNestedPinsOkIdx (trieSelf : FinalTrie md) (rP : Nat) (lps : List LevelParam) :
    List (Expr md) → Bool
  | [] => true
  | p :: rest =>
    !hasFvarFO p && looseBVarsBoundedFO rP p && constsResolveIdx trieSelf 0 p &&
    exprAllLevelParamsDefinedFO lps p && allNestedPinsOkIdx trieSelf rP lps rest

/-- First-order `lvls.all (Level.allParamsDefined lps)`. -/
def allLevelsParamsDefined (lps : List LevelParam) : List Level → Bool
  | [] => true
  | u :: rest => levelAllParamsDefinedFO lps u && allLevelsParamsDefined lps rest

/-- First-order twin of `nestedRuleShape` (zero `List.map`/`List.all`/`DecidableEq` closures). -/
def nestedRuleShapeFast (trie' trieSelf : FinalTrie md) (cvName : Key md)
    (lps : List LevelParam) (tyA : Expr md) (mI rP cnP j : Nat) :
    Option (List Level × List (Expr md)) :=
  if (findCVIdx trie' (auxKey (auxKey cvName .model) (.iota j))).isSome && decide (rP ≤ mI) then
    match stripPisFO mI tyA with
    | none => none
    | some p =>
      match p.2 with
      | .forallE dom _ _ =>
        match dom.getAppFn with
        | .const _D lvls =>
          let args := dom.getAppArgsFast
          let k := mI - rP
          let pins := mapLowerBVars k 0 (args.take cnP)
          if Nat.beq args.length (cnP + k) &&
              exprListEqFO (args.take cnP) (mapLiftLooseBVars k 0 pins) &&
              exprListEqFO (args.drop cnP) (mkBVarDesc k) &&
              allNestedPinsOkIdx trieSelf rP lps pins &&
              allLevelsParamsDefined lps lvls then
            some (lvls, pins)
          else none
        | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
        | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
        | .lit _ => none | .proj _ _ _ => none
      | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
      | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
      | .lit _ => none | .proj _ _ _ => none
  else none

/-! ## Concrete first-order `SilentM` constant & inductive checks -/

/-- Concrete first-order `checkConstantVal` at constant fuel `2^40` over `trie`. -/
def checkConstantValFast (trie : FinalTrie md) (cv : ConstantVal md)
    (natOps : Bool := true) : SilentM md (ConstantVal md) :=
  if (indexedFind? trie 0 cv.name).isSome then .error ()
  else if keyListContainsFO reservedBasisNames cv.name then .error ()
  else if keyIsProjFnShapeFO cv.name then .error ()
  else if !natListNodupFO cv.levelParams then .error ()
  else if !looseBVarsBoundedFO 0 cv.type then .error ()
  else if hasFvarFO cv.type then .error ()
  else
    match annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) false 0 cv.type with
    | .error _ => .error ()
    | .ok type' =>
      if !(exprAllLevelParamsDefinedFO cv.levelParams cv.type &&
          exprAllLevelParamsDefinedFO cv.levelParams type') then .error ()
      else if !constsResolveIdx trie 0 type' then .error ()
      else
        match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 type' with
        | .error _ => .error ()
        | .ok stype =>
          match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 stype with
          | .error _ => .error ()
          | .ok _ => .ok { cv with type := type' }

/-- Concrete first-order `checkStructDomsAt` over `trie`. -/
def checkStructDomsAtFast (trie : FinalTrie md) (off : Nat)
    (fvs doms : List (Expr md)) (natOps : Bool := true) : Nat → SilentM md Unit
  | 0 => .ok ()
  | j + 1 =>
    match fvs[j]? with
    | none => .error ()
    | some a =>
      match doms[j]? with
      | none => .error ()
      | some b =>
        match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) (off + j) a.fvarTypeD b with
        | .error _ => .error ()
        | .ok ok =>
          match ok with
          | true => checkStructDomsAtFast trie off fvs doms natOps j
          | false => .error ()

/-- Concrete first-order `checkStructProjTable`. -/
def checkStructProjTableFast (T C : Key md) (lps : List LevelParam) (nP nF : Nat)
    (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md) (env : Env md) :
    SilentM md (Env md) :=
  match structProjBodiesFO T nP nF cvCa.type with
  | none => .error ()
  | some bodies =>
    let trie := mkTrieOfEnv env
    if !(Nat.beq bodies.size nF && allProjBodyOkIdx lps trie nP bodies.toList) then .error ()
    else if !allProjFnFreeIdx trie T nF then .error ()
    else if (indexedFind? trie 0 (projTableName T)).isSome then .error ()
    else .ok ⟨.projInfo ⟨T, lps, nP, C, nF, resSort, bodies, guards, off⟩ :: env.consts⟩

/-- Concrete first-order `whnfTelescope` over `trie`. -/
def whnfTelescopeFast (trie : FinalTrie md) (natOps : Bool := true) :
    Nat → Nat → Expr md → SilentM md (List (Expr md × BinderMeta) × Level)
  | i, 0, e =>
    match whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) i e with
    | .error _ => .error ()
    | .ok w =>
      match w with
      | .sort s => .ok ([], s)
      | .bvar _ => .error () | .fvar _ _ => .error () | .const _ _ => .error ()
      | .app _ _ => .error () | .lam _ _ _ => .error () | .forallE _ _ _ => .error ()
      | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()
  | i, n + 1, e =>
    match whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) i e with
    | .error _ => .error ()
    | .ok e' =>
      match e' with
      | .forallE dom body bm =>
        match whnfTelescopeFast trie natOps (i + 1) n (instantiate1FO body (.fvar i dom) 0) with
        | .error _ => .error ()
        | .ok r => .ok ((dom, bm) :: r.1, r.2)
      | .bvar _ => .error () | .fvar _ _ => .error () | .sort _ => .error ()
      | .const _ _ => .error () | .app _ _ => .error () | .lam _ _ _ => .error ()
      | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()

/-- Concrete first-order `checkSumTele` over `trie` (fallback helper avoids wildcard join point). -/
@[inline] def checkSumTeleFallbackFast (trie : FinalTrie md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) (natOps : Bool := true) : SilentM md (ConstantVal md × Level) :=
  match whnfTelescopeFast trie natOps 0 n cvTa₀.type with
  | .error _ => .error ()
  | .ok r =>
    match checkConstantValFast trie { cv with type := closeTelescope r.1 0 (.sort r.2) } natOps with
    | .error _ => .error ()
    | .ok cvTa => .ok (cvTa, r.2)

/-- Concrete first-order `checkSumTele` over `trie`. -/
def checkSumTeleFast (trie : FinalTrie md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) (natOps : Bool := true) : SilentM md (ConstantVal md × Level) :=
  match stripPisFO n cvTa₀.type with
  | none => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
  | some p =>
    match p.2 with
    | .sort s => .ok (cvTa₀, s)
    | .bvar _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
    | .fvar _ _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
    | .const _ _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
    | .app _ _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
    | .lam _ _ _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
    | .forallE _ _ _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
    | .letE _ _ _ _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
    | .lit _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps
    | .proj _ _ _ => checkSumTeleFallbackFast trie cv n cvTa₀ natOps

/-- First-order `InductiveShape.withSort` using `levelIsZeroFO` (zero `Level.simplify`/`Level.decEq`). -/
@[inline] def inductiveShapeWithSortFO (p : InductiveShape md) (s : Level) : InductiveShape md :=
  { p with resSort := s, isProp := levelIsZeroFO s }

/-- Concrete first-order `checkSumInd` at `nativeCapsAtFO · isRec`. -/
def checkSumIndFast (env : Env md) (p : InductiveShape md) (isRec : Bool)
    (natOps : Bool := true) :
    SilentM md (Env md × ConstantVal md × InductiveShape md) :=
  let trie := mkTrieOfEnv env
  match checkConstantValFast trie p.cvT natOps with
  | .error _ => .error ()
  | .ok cvTa₀ =>
    match checkSumTeleFast trie p.cvT (p.nP + p.nIdx) cvTa₀ natOps with
    | .error _ => .error ()
    | .ok (cvTa, s) =>
      match stripPisFO (p.nP + p.nIdx) cvTa.type with
      | none => .error ()
      | some (_, tbody) =>
        if exprEqFO tbody (Expr.sort s) then
          let p' := inductiveShapeWithSortFO p s
          .ok (⟨.indInfo cvTa (nativeCapsAtFO p' isRec) :: env.consts⟩, cvTa, p')
        else .error ()

/-- Concrete first-order `checkStructFieldSortsI` over `trie`. -/
def checkStructFieldSortsIFast (trie : FinalTrie md) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) (natOps : Bool := true) :
    Nat → SilentM md (List Level)
  | 0 => .ok []
  | j + 1 =>
    match fvs[j]? with
    | none => .error ()
    | some fv =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) (nP + j) fv.fvarTypeD with
      | .error _ => .error ()
      | .ok ty =>
        match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) (nP + j) ty with
        | .error _ => .error ()
        | .ok u =>
          if !isProp then
            match Level.leqPure fastCheckFuel u s with
            | none => .error ()
            | some b =>
              if b then
                match checkStructFieldSortsIFast trie isProp large s nP fvs idxArgs natOps j with
                | .error _ => .error ()
                | .ok rest => .ok (rest ++ [u])
              else .error ()
          else if large then
            if levelIsZeroFO u || exprListContainsFO idxArgs fv then
              match checkStructFieldSortsIFast trie isProp large s nP fvs idxArgs natOps j with
              | .error _ => .error ()
              | .ok rest => .ok (rest ++ [u])
            else .error ()
          else
            match checkStructFieldSortsIFast trie isProp large s nP fvs idxArgs natOps j with
            | .error _ => .error ()
            | .ok rest => .ok (rest ++ [u])

/-- Concrete first-order `normPosDom` over `trie`. -/
def normPosDomFast (trie : FinalTrie md) (T : Key md) (natOps : Bool := true) :
    Nat → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _ => .error ()
  | d, n + 1, e =>
    if !exprMentionsConstFO T e then .ok e
    else
      match whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d e with
      | .error _ => .error ()
      | .ok w =>
        if !exprMentionsConstFO T w then .ok w
        else
          match w with
          | .forallE dom body bm =>
            if exprMentionsConstFO T dom then .error ()
            else
              match normPosDomFast trie T natOps (d + 1) n (instantiate1FO body (.fvar d dom) 0) with
              | .error _ => .error ()
              | .ok body' => .ok (.forallE dom (abstract1FO body' d 0) bm)
          | .bvar _ => .ok w | .fvar _ _ => .ok w | .sort _ => .ok w | .const _ _ => .ok w
          | .app _ _ => .ok w | .lam _ _ _ => .ok w | .letE _ _ _ _ => .ok w
          | .lit _ => .ok w | .proj _ _ _ => .ok w

/-- Concrete first-order `normFieldDoms` over `trie`. -/
def normFieldDomsFast (trie : FinalTrie md) (T : Key md) (natOps : Bool := true) :
    Nat → Nat → Expr md → SilentM md (List (Expr md × BinderMeta) × Expr md)
  | _, 0, e => .ok ([], e)
  | i, n + 1, e =>
    match e with
    | .forallE dom body bm =>
      match normPosDomFast trie T natOps i 1024 dom with
      | .error _ => .error ()
      | .ok dom' =>
        match normFieldDomsFast trie T natOps (i + 1) n (instantiate1FO body (.fvar i dom) 0) with
        | .error _ => .error ()
        | .ok r => .ok ((dom', bm) :: r.1, r.2)
    | .bvar _ => .error () | .fvar _ _ => .error () | .sort _ => .error ()
    | .const _ _ => .error () | .app _ _ => .error () | .lam _ _ _ => .error ()
    | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()

/-- Concrete first-order `normCtorVal` over `trie`. -/
def normCtorValFast (trie : FinalTrie md) (T : Key md) (nP nF : Nat)
    (cvC cvCa : ConstantVal md) (natOps : Bool := true) : SilentM md (ConstantVal md) :=
  match stripPisFO nP cvCa.type with
  | none => .error ()
  | some p =>
    match openPisAtFvarsFO nP cvCa.type 0 with
    | none => .error ()
    | some q =>
      let pbs := zipParamBinders q.1 p.1
      match normFieldDomsFast trie T natOps nP nF q.2 with
      | .error _ => .error ()
      | .ok r =>
        let ty' := closeTelescope (pbs ++ r.1) 0 r.2
        if exprEqFO ty' cvCa.type then .ok cvCa
        else checkConstantValFast trie { cvC with type := ty' } natOps

/-- Concrete first-order `checkSumCtor` over `(trie₀, trie)`. -/
def checkSumCtorFast (trie₀ trie : FinalTrie md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) (natOps : Bool := true) :
    SilentM md (ConstantVal md × List Level) :=
  match checkConstantValFast trie cvC natOps with
  | .error _ => .error ()
  | .ok cvCa₀ =>
    match normCtorValFast trie T nP nF cvC cvCa₀ natOps with
    | .error _ => .error ()
    | .ok cvCa =>
      match stripPisFO (nP + nF) cvCa.type with
      | none => .error ()
      | some (_, cbody) =>
        if !structCtorResidOkFO T lps nP nF nIdx cbody then .error ()
        else
          match openPisAtFvarsFO nP cvCa.type 0 with
          | none => .error ()
          | some cq =>
            match openPisAtFvarsFO nP cvTa.type 0 with
            | none => .error ()
            | some tq =>
              match checkStructDomsAtFast trie 0 cq.1 (mapFvarTypeD tq.1) natOps nP with
              | .error _ => .error ()
              | .ok _ =>
                match openPisAtFvarsFO nF cq.2 nP with
                | none => .error ()
                | some xq =>
                  let rArgs := xq.2.getAppArgsFast
                  if !(exprEqFO xq.2.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
                      exprListEqFO (rArgs.take nP) cq.1 &&
                      Nat.beq rArgs.length (nP + nIdx)) then .error ()
                  else if !allFvarTypeDResolveIdx trie₀ xq.1 then .error ()
                  else if !allExprResolveIdx trie₀ (rArgs.drop nP) then .error ()
                  else
                    match checkStructFieldSortsIFast trie isProp large resSort nP xq.1
                        (rArgs.drop nP) natOps nF with
                    | .error _ => .error ()
                    | .ok sorts => .ok (cvCa, sorts)

/-- Concrete first-order `checkSumCtors` over `(trie₀, trie)`. -/
def checkSumCtorsFast (trie₀ trie : FinalTrie md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) (natOps : Bool := true) :
    List (ConstantVal md × Nat) → SilentM md (List (ConstantVal md × Nat) × List (List Level))
  | [] => .ok ([], [])
  | c :: cs =>
    match checkSumCtorFast trie₀ trie T lps nP nIdx resSort isProp large c.1 c.2 cvTa natOps with
    | .error _ => .error ()
    | .ok (cvCa, sorts) =>
      match checkSumCtorsFast trie₀ trie T lps nP nIdx resSort isProp large cvTa natOps cs with
      | .error _ => .error ()
      | .ok (rest, srest) => .ok ((cvCa, c.2) :: rest, sorts :: srest)

/-- Concrete first-order `checkNativeRules` over `trieR`. -/
def checkNativeRulesFast (trieR : FinalTrie md) (rlps : List LevelParam) (T : Key md)
    (lps : List LevelParam) (elim : LevelParam) (large : Bool) (nP nIdx : Nat)
    (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) : Nat → Nat → SilentM md (List (Expr md))
  | 0, _ => .ok []
  | k + 1, j =>
    match structRecRhsRFast T lps elim large nP nIdx tty ctors recC rlvls j with
    | none => .error ()
    | some rhs =>
      if !(exprAllLevelParamsDefinedFO rlps rhs && constsResolveIdx trieR 0 rhs &&
          looseBVarsBoundedFO 0 rhs && !hasFvarFO rhs) then .error ()
      else
        match checkNativeRulesFast trieR rlps T lps elim large nP nIdx tty ctors recC rlvls k
            (j + 1) with
        | .error _ => .error ()
        | .ok rest => .ok (rhs :: rest)

/-- Concrete first-order `checkNativeRec`. -/
def checkNativeRecFast (env : Env md) (p : NativeParts md)
    (cvTa : ConstantVal md) (ctorsA : List (ConstantVal md × Nat))
    (natOps : Bool := true) :
    SilentM md (ConstantVal md × List (Expr md)) :=
  if nativeRecLpsOkFO p.toInductiveShape then
    if p.recPinned then
      let trie := mkTrieOfEnv env
      match checkConstantValFast trie p.cvR natOps with
      | .error _ => .error ()
      | .ok cvRi =>
        let T := p.cvT.name
        let lps := p.cvT.levelParams
        let ctors := nativeCtors4FO ctorsA p.kinds
        match structRecTyRFast T lps p.elim p.large p.nP p.nIdx cvTa.type ctors with
        | none => .error ()
        | some recTy =>
          if exprAllLevelParamsDefinedFO p.cvR.levelParams recTy && constsResolveIdx trie 0 recTy &&
              looseBVarsBoundedFO 0 recTy && !hasFvarFO recTy then
            match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 recTy with
            | .error _ => .error ()
            | .ok sty =>
              match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 sty with
              | .error _ => .error ()
              | .ok _ =>
                match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 cvRi.type recTy with
                | .error _ => .error ()
                | .ok b =>
                  if b then
                    let cvRa : ConstantVal md := ⟨p.cvR.name, p.cvR.levelParams, recTy⟩
                    match checkNativeRulesFast (trie.overlay (.recInfo cvRa p.majorIdx p.rulePrefix []))
                        p.cvR.levelParams T lps p.elim p.large p.nP p.nIdx
                        cvTa.type ctors p.cvR.name (levelParamsToLevels p.cvR.levelParams)
                        ctors.length 0 with
                    | .error _ => .error ()
                    | .ok rhss => .ok (cvRa, rhss)
                  else .error ()
          else .error ()
    else .error ()
  else .error ()

/-- Concrete first-order `checkNativeTable`. -/
def checkNativeTableFast (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat))
    (sortss : List (List Level)) (env : Env md) : SilentM md (Env md) :=
  match ctorsA with
  | [] => .ok env
  | cA :: restC =>
    match restC with
    | _ :: _ => .ok env
    | [] =>
      match sortss with
      | [] => .ok env
      | sorts :: restS =>
        match restS with
        | _ :: _ => .ok env
        | [] =>
          if Nat.beq p.nIdx 0 then
            checkStructProjTableFast p.cvT.name cA.1.name p.cvT.levelParams p.nP cA.2 p.resSort
              (structProjGuardsFO cA.1.type p.nP cA.2 sorts) 1 cA.1 env
          else .ok env

/-- Concrete first-order `classifyFixKinds`. -/
def classifyFixKindsFast (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) : SilentM md (List (List RecFieldKind)) :=
  match mapRecCtorKinds T lps nP nIdx ctorsA with
  | none => .error ()
  | some kinds =>
    if kindsAnyNeg kinds then .error ()
    else if kindsAnyUnsup kinds then .error ()
    else .ok kinds

/-- Concrete first-order `checkNativePass`. -/
def checkNativePassFast (env : Env md) (p₀ : NativeParts md) (isRec : Bool)
    (natOps : Bool := true) :
    SilentM md (NativePass md (Env md) × Bool) :=
  match checkSumIndFast env p₀.toInductiveShape isRec natOps with
  | .error _ => .error ()
  | .ok (env₁, cvTa, p₁) =>
    let pC := p₀.complete p₁
    let trie₁ := mkTrieOfEnv env₁
    match checkSumCtorsFast trie₁ trie₁ pC.cvT.name pC.cvT.levelParams pC.nP
        pC.nIdx pC.resSort pC.isProp pC.large cvTa natOps pC.ctors with
    | .error _ => .error ()
    | .ok (ctorsA, sortss) =>
      match classifyFixKindsFast pC.cvT.name pC.cvT.levelParams pC.nP pC.nIdx ctorsA with
      | .error _ => .error ()
      | .ok kinds =>
        let p := pC.withKinds kinds
        .ok (⟨env₁, cvTa, p, ctorsA, sortss⟩, indCapsEqFO (nativeCapsFO p) (nativeCapsAtFO p₁ isRec))

/-- Concrete first-order `checkNativeTail`. -/
def checkNativeTailFast (env : Env md) (q : NativePass md (Env md))
    (natOps : Bool := true) : SilentM md (Env md) :=
  let p := q.p
  if p.large && !p.resSort.isNeverZero && decide (2 ≤ p.ctors.length) then .error ()
  else
    match openPisAtFvarsFO (p.nP + p.nIdx) q.cvTa.type 0 with
    | none => .error ()
    | some tq =>
      let trie₁ := mkTrieOfEnv q.env₁
      match checkStructFieldSortsIFast trie₁ true false p.resSort p.nP
          (tq.1.drop p.nP) [] natOps p.nIdx with
      | .error _ => .error ()
      | .ok _ =>
        let trie₀ := mkTrieOfEnv env
        if !nativeFieldsOkIdx trie₀ p.cvT.name p.cvT.levelParams p.nP p.nIdx q.ctorsA p.kinds then
          .error ()
        else if !nativeRulesOkFast p.cvR.name (levelParamsToLevels p.cvR.levelParams) .never
            p.nP p.ctors.length q.ctorsA p.kinds p.rhss p.cvR.type then
          .error ()
        else
          let env₂ := consSumCtors p.nP q.ctorsA q.env₁
          match checkNativeRecFast env₂ p q.cvTa q.ctorsA natOps with
          | .error _ => .error ()
          | .ok (cvRa, rhss) =>
            if !allRecRulePlain cvRa.type p.majorIdx p.rulePrefix p.nP q.ctorsA then .error ()
            else
              let trie₂ := mkTrieOfEnv env₂
              checkNativeTableFast p q.ctorsA q.sortss
                ⟨.recInfo cvRa p.majorIdx p.rulePrefix
                  (sumRulesIdx trie₂ cvRa.name p.nP p.majorIdx p.rulePrefix cvRa.type
                    q.ctorsA rhss) :: env₂.consts⟩

/-- **Concrete first-order `checkNative`**: zero `[Monad m]`, zero `CheckerOps`,
zero closure dispatch, literal `2^40` fuel into `CoreFast`/`LevelFast`. -/
def checkNativeFast (env : Env md) (p₀ : NativeParts md)
    (natOps : Bool := true) : SilentM md (Env md) :=
  if !keysNodupFO (mapCtorNames p₀.ctors) then .error ()
  else
    match checkNativePassFast env p₀ (nativeRawRecFO p₀) natOps with
    | .error _ => .error ()
    | .ok (q, settled) =>
      if settled then checkNativeTailFast env q natOps
      else
        match checkNativePassFast env p₀ (nativeIsRecFO q.p.kinds) natOps with
        | .error _ => .error ()
        | .ok (q', settled') =>
          if settled' then checkNativeTailFast env q' natOps
          else .error ()

/-! ## Concrete first-order `SilentM` modeled-inductive checker (`checkModeledFO`) -/

/-- Concrete first-order `checkDefEqList` over `trie`. -/
def checkDefEqListFast (trie : FinalTrie md) (depth : Nat)
    (as bs : List (Expr md)) (natOps : Bool := true) : SilentM md Unit :=
  match as with
  | [] =>
    match bs with
    | [] => .ok ()
    | _ :: _ => .error ()
  | a :: as' =>
    match bs with
    | [] => .error ()
    | b :: bs' =>
      match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) depth a b with
      | .error _ => .error ()
      | .ok ok =>
        match ok with
        | true => checkDefEqListFast trie depth as' bs' natOps
        | false => .error ()

/-- Concrete first-order `checkAnnotList` over `trie`. -/
def checkAnnotListFast (trie : FinalTrie md) (depth : Nat) (natOps : Bool := true) :
    List (Expr md) → SilentM md Unit
  | [] => .ok ()
  | a :: as =>
    match annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) false depth a with
    | .error _ => .error ()
    | .ok aA => if exprEqFO aA a then checkAnnotListFast trie depth natOps as else .error ()

/-- Concrete first-order `checkTypedList` over `trie`. -/
def checkTypedListFast (trie : FinalTrie md) (depth : Nat)
    (as ts : List (Expr md)) (natOps : Bool := true) : SilentM md Unit :=
  match as with
  | [] =>
    match ts with
    | [] => .ok ()
    | _ :: _ => .error ()
  | a :: as' =>
    match ts with
    | [] => .error ()
    | t :: ts' =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) depth a with
      | .error _ => .error ()
      | .ok ty =>
        match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) depth ty t with
        | .error _ => .error ()
        | .ok ok =>
          match ok with
          | true => checkTypedListFast trie depth as' ts' natOps
          | false => .error ()

/-- Concrete first-order `checkIotaSidesTy .verified` over `trieSelf` (`ℓA`/`cvName` are
carried only to mirror the reference signature). -/
def checkIotaSidesTyFast (trieSelf : FinalTrie md) (depth : Nat)
    (alphaS lhsS rhsS : Expr md) (_ℓA : Level) (_cvName : Key md)
    (natOps : Bool := true) : SilentM md Unit :=
  match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trieSelf) depth lhsS with
  | .error _ => .error ()
  | .ok tl =>
    match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trieSelf) depth tl alphaS with
    | .error _ => .error ()
    | .ok ok1 =>
      match ok1 with
      | false => .error ()
      | true =>
        match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trieSelf) depth rhsS with
        | .error _ => .error ()
        | .ok tr =>
          match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trieSelf) depth tr alphaS with
          | .error _ => .error ()
          | .ok ok2 =>
            match ok2 with
            | true => .ok ()
            | false => .error ()

/-- Concrete first-order `checkIotaThm .verified` over `(trie', trieSelf)`, mirroring the
reference statement order one step at a time. -/
def checkIotaThmFast (trie' trieSelf : FinalTrie md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (cvj : ConstantVal md)
    (cnP cnF : Nat) (rhsA : Expr md) (natOps : Bool := true) : SilentM md Unit :=
  match findCVIdx trie' (auxKey (auxKey cvName .model) (.iota j)) with
  | none => .error ()
  | some cvt =>
    if natListEqFO cvt.levelParams lps then
      let depth := rP + cnF
      match openPisAtFvarsFO depth cvt.type 0 with
      | none => .error ()
      | some p0 =>
        let fvs := p0.1
        let tbody := p0.2
        let targs := tbody.getAppArgsFast
        if isEqHeadFO tbody.getAppFn then
          if Nat.beq targs.length 3 then
            let lhsS := targs.getD 1 (.bvar 0)
            let rhsS := targs.getD 2 (.bvar 0)
            let xFvs := fvs.drop rP
            let largs := lhsS.getAppArgsFast
            if exprEqFO lhsS.getAppFn
                (Expr.const (renameKeyBlock blockNames cvName) (levelParamsToLevels lps)) then
              if Nat.beq largs.length (mI + 1) then
                if exprListEqFO (largs.take rP) (fvs.take rP) then
                  let major := largs.getLastD (.bvar 0)
                  if exprEqFO major
                      (Expr.mkAppN
                        (.const (renameKeyBlock blockNames r.ctor)
                          (levelParamsToLevels cvj.levelParams))
                        (fvs.take cnP ++ xFvs)) then
                    if ctorTeleOkFO cvj.type (cnP + cnF) then
                      match instPisAtFO (fvs.take cnP ++ xFvs)
                          (renameConstsBlock blockNames cvj.type) with
                      | none => .error ()
                      | some p1 =>
                        let cdoms := p1.1
                        let cres := p1.2
                        if Nat.beq cres.getAppArgsFast.length (cnP + (mI - rP)) then
                          match checkDefEqListFast trieSelf depth
                              ((largs.drop rP).take (mI - rP))
                              (cres.getAppArgsFast.drop cnP) natOps with
                          | .error _ => .error ()
                          | .ok _ =>
                            match checkDefEqListFast trieSelf depth (mapFvarTypeD xFvs)
                                (cdoms.drop cnP) natOps with
                            | .error _ => .error ()
                            | .ok _ =>
                              match instPisAtFO (fvs.take rP)
                                  (renameConstsBlock blockNames tyA) with
                              | none => .error ()
                              | some p2 =>
                                match checkDefEqListFast trieSelf depth
                                    (mapFvarTypeD (fvs.take rP)) p2.1 natOps with
                                | .error _ => .error ()
                                | .ok _ =>
                                  match openPisAtFvarsFO rP tyA 0 with
                                  | none => .error ()
                                  | some p3 =>
                                    let fvsP := p3.1
                                    match instPisAtFO (fvsP.take cnP) cvj.type with
                                    | none => .error ()
                                    | some p4 =>
                                      match checkDefEqListFast trieSelf depth
                                          (mapFvarTypeD (fvsP.take cnP)) p4.1 natOps with
                                      | .error _ => .error ()
                                      | .ok _ =>
                                        match openPisAtFvarsFO cnF p4.2 rP with
                                        | none => .error ()
                                        | some p5 =>
                                          let xFvsP := p5.1
                                          match instLamsAtFO (fvsP ++ xFvsP) rhsA with
                                          | none => .error ()
                                          | some p6 =>
                                            match checkDefEqListFast trieSelf depth
                                                (mapFvarTypeD (fvsP ++ xFvsP)) p6.1 natOps with
                                            | .error _ => .error ()
                                            | .ok _ =>
                                              let rhsApplied :=
                                                Expr.mkAppN
                                                  (renameConstsBlock blockNames rhsA) fvs
                                              match isDefEqFinal fastCheckFuel
                                                  (mkFinalEnvAt0With natOps trieSelf)
                                                  depth rhsS rhsApplied with
                                              | .error _ => .error ()
                                              | .ok b =>
                                                if b then
                                                  checkIotaSidesTyFast trieSelf depth
                                                    (targs.getD 0 (.bvar 0)) lhsS rhsS
                                                    (eqHeadLevelFO tbody.getAppFn) cvName natOps
                                                else .error ()
                        else .error ()
                    else .error ()
                  else .error ()
                else .error ()
              else .error ()
            else .error ()
          else .error ()
        else .error ()
    else .error ()

/-- Concrete first-order `checkIotaThmN .verified` over `(trie', trieSelf)`, mirroring the
reference statement order one step at a time. -/
def checkIotaThmNFast (trie' trieSelf : FinalTrie md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (cvj : ConstantVal md)
    (cnP cnF : Nat) (rhsA : Expr md) (natOps : Bool := true) : SilentM md (RecRuleFire md) :=
  match nestedRuleShapeFast trie' trieSelf cvName lps tyA mI rP cnP j with
  | none => .error ()
  | some (lvls, pins) =>
    match findCVIdx trie' (auxKey (auxKey cvName .model) (.iota j)) with
    | none => .error ()
    | some cvt =>
      if natListEqFO cvt.levelParams lps then
        let depth := rP + cnF
        match openPisAtFvarsFO depth cvt.type 0 with
        | none => .error ()
        | some p0 =>
          let fvs := p0.1
          let tbody := p0.2
          let targs := tbody.getAppArgsFast
          if isEqHeadFO tbody.getAppFn then
            if Nat.beq targs.length 3 then
              let lhsS := targs.getD 1 (.bvar 0)
              let rhsS := targs.getD 2 (.bvar 0)
              let xFvs := fvs.drop rP
              let pinsF := mapInstSpineBlock blockNames (fvs.take rP) (rP - 1) pins
              let largs := lhsS.getAppArgsFast
              if exprEqFO lhsS.getAppFn
                  (Expr.const (renameKeyBlock blockNames cvName) (levelParamsToLevels lps)) then
                if Nat.beq largs.length (mI + 1) then
                  if exprListEqFO (largs.take rP) (fvs.take rP) then
                    let major := largs.getLastD (.bvar 0)
                    if exprEqFO major
                        (Expr.mkAppN (.const (renameKeyBlock blockNames r.ctor) lvls)
                          (pinsF ++ xFvs)) then
                      if ctorTeleOkFO cvj.type (cnP + cnF) then
                        match instPisAtFO (pinsF ++ xFvs)
                            (renameConstsBlock blockNames
                              (exprInstLevelParamsFO cvj.levelParams lvls cvj.type)) with
                        | none => .error ()
                        | some p2 =>
                          let cdoms := p2.1
                          let cres := p2.2
                          if Nat.beq cres.getAppArgsFast.length (cnP + (mI - rP)) then
                            match checkDefEqListFast trieSelf depth
                                ((largs.drop rP).take (mI - rP))
                                (cres.getAppArgsFast.drop cnP) natOps with
                            | .error _ => .error ()
                            | .ok _ =>
                              match checkDefEqListFast trieSelf depth (mapFvarTypeD xFvs)
                                  (cdoms.drop cnP) natOps with
                              | .error _ => .error ()
                              | .ok _ =>
                                match instPisAtFO (fvs.take rP)
                                    (renameConstsBlock blockNames tyA) with
                                | none => .error ()
                                | some p3 =>
                                  match checkDefEqListFast trieSelf depth
                                      (mapFvarTypeD (fvs.take rP)) p3.1 natOps with
                                  | .error _ => .error ()
                                  | .ok _ =>
                                    match openPisAtFvarsFO rP tyA 0 with
                                    | none => .error ()
                                    | some p4 =>
                                      let fvsP := p4.1
                                      let pinsP :=
                                        mapInstSpinePlain (fvsP.take rP) (rP - 1) pins
                                      match checkAnnotListFast trieSelf depth natOps pinsP with
                                      | .error _ => .error ()
                                      | .ok _ =>
                                        match instPisAtFO pinsP
                                            (exprInstLevelParamsFO cvj.levelParams lvls cvj.type) with
                                        | none => .error ()
                                        | some p5 =>
                                          match checkTypedListFast trieSelf depth pinsP p5.1 natOps with
                                          | .error _ => .error ()
                                          | .ok _ =>
                                            match openPisAtFvarsFO cnF p5.2 rP with
                                            | none => .error ()
                                            | some p6 =>
                                              let xFvsP := p6.1
                                              let crest2P := p6.2
                                              if Nat.beq crest2P.getAppArgsFast.length
                                                  (cnP + (mI - rP)) then
                                                match instLamsAtFO (fvsP ++ xFvsP) rhsA with
                                                | none => .error ()
                                                | some p7 =>
                                                  match checkDefEqListFast trieSelf depth
                                                      (mapFvarTypeD (fvsP ++ xFvsP)) p7.1 natOps with
                                                  | .error _ => .error ()
                                                  | .ok _ =>
                                                    let rhsApplied :=
                                                      Expr.mkAppN
                                                        (renameConstsBlock blockNames rhsA) fvs
                                                    match isDefEqFinal fastCheckFuel
                                                        (mkFinalEnvAt0With natOps trieSelf)
                                                        depth rhsS rhsApplied with
                                                    | .error _ => .error ()
                                                    | .ok b =>
                                                      if b then
                                                        match checkIotaSidesTyFast trieSelf depth
                                                            (targs.getD 0 (.bvar 0)) lhsS rhsS
                                                            (eqHeadLevelFO tbody.getAppFn)
                                                            cvName natOps with
                                                        | .error _ => .error ()
                                                        | .ok _ => .ok (.nested lvls pins)
                                                      else .error ()
                                              else .error ()
                          else .error ()
                      else .error ()
                    else .error ()
                  else .error ()
                else .error ()
              else .error ()
            else .error ()
          else .error ()
      else .error ()

/-- Concrete first-order `checkIotaRule .verified` over `(trie', trieSelf)`. -/
def checkIotaRuleFast (trie' trieSelf : FinalTrie md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (natOps : Bool := true) : SilentM md (RecRule md) :=
  match indexedFind? trie' 0 r.ctor with
  | none => .error ()
  | some ci =>
    match ci with
    | .ctorInfo cvj cnP cnF =>
      if Nat.beq r.nfields cnF then
        if looseBVarsBoundedFO 0 r.rhs then
          if hasFvarFO r.rhs then .error ()
          else
            match annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trieSelf) false 0 r.rhs with
            | .error _ => .error ()
            | .ok rhsA =>
              if exprAllLevelParamsDefinedFO lps rhsA then
                if constsResolveIdx trieSelf 0 rhsA then
                  if (stripLamsFO (rP + cnF) rhsA).isSome then
                    match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trieSelf) 0 rhsA with
                    | .error _ => .error ()
                    | .ok _ =>
                      if recRulePlainFO tyA mI rP cnP cvj.levelParams then
                        match checkIotaThmFast trie' trieSelf blockNames cvName lps tyA mI rP j r
                            cvj cnP cnF rhsA natOps with
                        | .error _ => .error ()
                        | .ok _ =>
                          .ok (recRuleBitsIdx trie' cvName
                            { r with rhs := rhsA, ctorParams := cnP, fire := .plain,
                                     paramsBlind := false })
                      else
                        match checkIotaThmNFast trie' trieSelf blockNames cvName lps tyA mI rP j r
                            cvj cnP cnF rhsA natOps with
                        | .error _ => .error ()
                        | .ok fire =>
                          .ok (recRuleBitsIdx trie' cvName
                            { r with rhs := rhsA, ctorParams := cnP, fire := fire,
                                     paramsBlind := false })
                  else .error ()
                else .error ()
              else .error ()
        else .error ()
      else .error ()
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .indInfo _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

/-- Concrete first-order `checkIotaRules .verified` over `(trie', trieSelf)`. -/
def checkIotaRulesFast (trie' trieSelf : FinalTrie md) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP : Nat) (natOps : Bool := true) :
    Nat → List (RecRule md) → SilentM md (List (RecRule md))
  | _, [] => .ok []
  | j, r :: rest =>
    match checkIotaRuleFast trie' trieSelf blockNames cvName lps tyA mI rP j r natOps with
    | .error _ => .error ()
    | .ok r' =>
      match checkIotaRulesFast trie' trieSelf blockNames cvName lps tyA mI rP natOps (j + 1) rest with
      | .error _ => .error ()
      | .ok rest' => .ok (r' :: rest')

/-- Concrete first-order `checkMemberVal` over `trie'`. -/
def checkMemberValFast (blockNames : List (Key md)) (trie' : FinalTrie md)
    (cv : ConstantVal md) (natOps : Bool := true) : SilentM md (ConstantVal md) :=
  match checkConstantValFast trie' cv natOps with
  | .error _ => .error ()
  | .ok cvA =>
    if keyIsModelSuffixFO cvA.name then .error ()
    else
      match indexedFind? trie' 0 (auxKey cvA.name .model) with
      | none => .error ()
      | some ci =>
        match ci with
        | .defnInfo cvm _ _ =>
          if natListEqFO cvm.levelParams cvA.levelParams &&
              exprEqFO (renameConstsBlock blockNames cvA.type) cvm.type then
            .ok cvA
          else .error ()
        | .axiomInfo _ => .error () | .thmInfo _ _ => .error () | .indInfo _ _ => .error ()
        | .ctorInfo _ _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

/-- Concrete first-order `checkIndMember`. -/
def checkIndMemberFast (blockNames : List (Key md)) (caps : IndCaps md)
    (env' : Env md) (ci : ConstantInfo md) (natOps : Bool := true) : SilentM md (Env md) :=
  match checkMemberValFast blockNames (mkTrieOfEnv env') ci.toConstantVal natOps with
  | .error _ => .error ()
  | .ok cvA =>
    match ci with
    | .indInfo _ _ => .ok ⟨.indInfo cvA caps :: env'.consts⟩
    | .ctorInfo _ nP nF => .ok ⟨.ctorInfo cvA nP nF :: env'.consts⟩
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

/-- Concrete first-order `nonrecs.foldlM (checkIndMember ops blockNames caps) env`. -/
def checkIndMembersFast (blockNames : List (Key md)) (caps : IndCaps md)
    (natOps : Bool := true) :
    Env md → List (ConstantInfo md) → SilentM md (Env md)
  | env, [] => .ok env
  | env, ci :: rest =>
    match checkIndMemberFast blockNames caps env ci natOps with
    | .error _ => .error ()
    | .ok env' => checkIndMembersFast blockNames caps natOps env' rest

/-- Concrete first-order `provisionRecs`. -/
def provisionRecsFast (blockNames : List (Key md)) (natOps : Bool := true) :
    Env md → List (ConstantInfo md) →
    SilentM md (Env md × List (ConstantVal md × Nat × Nat × List (RecRule md)))
  | envAcc, [] => .ok (envAcc, [])
  | envAcc, ci :: rest =>
    match ci with
    | .recInfo _ mI rP rules =>
      match checkMemberValFast blockNames (mkTrieOfEnv envAcc) ci.toConstantVal natOps with
      | .error _ => .error ()
      | .ok cvA =>
        match provisionRecsFast blockNames natOps ⟨.recInfo cvA mI rP [] :: envAcc.consts⟩ rest with
        | .error _ => .error ()
        | .ok (envSelf, others) => .ok (envSelf, (cvA, mI, rP, rules) :: others)
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .indInfo _ _ => .error () | .ctorInfo _ _ _ => .error () | .projInfo _ => .error ()

/-- Concrete first-order `checked.foldlM ...` in `checkIndRecs`. -/
def installModeledRecsFast (trie₂ trieSelf : FinalTrie md) (blockNames : List (Key md))
    (natOps : Bool := true) :
    Env md → List (ConstantVal md × Nat × Nat × List (RecRule md)) → SilentM md (Env md)
  | acc, [] => .ok acc
  | acc, c :: rest =>
    match checkIotaRulesFast trie₂ trieSelf blockNames c.1.name
        c.1.levelParams c.1.type c.2.1 c.2.2.1 natOps 0 c.2.2.2 with
    | .error _ => .error ()
    | .ok rules' =>
      installModeledRecsFast trie₂ trieSelf blockNames natOps
        ⟨.recInfo c.1 c.2.1 c.2.2.1 rules' :: acc.consts⟩ rest

/-- Concrete first-order `checkIndRecs .verified`. -/
def checkIndRecsFast (blockNames : List (Key md)) (env₂ : Env md)
    (recs : List (ConstantInfo md)) (natOps : Bool := true) : SilentM md (Env md) :=
  match recs with
  | [] => .ok env₂
  | _ :: _ =>
    let trie₂ := mkTrieOfEnv env₂
    if !optIsEqAFO (indexedFind? trie₂ 0 eqName) then .error ()
    else
      match provisionRecsFast blockNames natOps env₂ recs with
      | .error _ => .error ()
      | .ok (envSelf, checked) =>
        installModeledRecsFast trie₂ (mkTrieOfEnv envSelf) blockNames natOps env₂ checked

/-- **Concrete first-order `checkModeledFast`**: zero `[Monad m]`, zero `CheckerOps`,
zero closure dispatch, literal `2^40` fuel into `CoreFast`/`LevelFast`. -/
def checkModeledFO (env : Env md) (block : List (ConstantInfo md))
    (natOps : Bool := true) : SilentM md (Env md) :=
  let recs := filterRecs block
  let nonrecs := filterNonRecs block
  if !recsFormSuffixFO block then .error ()
  else
    let blockNames := mapConstNames block
    match checkIndMembersFast blockNames {} natOps env nonrecs with
    | .error _ => .error ()
    | .ok env₂ => checkIndRecsFast blockNames env₂ recs natOps

end Ix.Kernel
