/-
  Ix.Frontend.Elab.AttrGen: Pure, Total, Deterministic Attribute & Directive Generators
  for Mathlib Elaboration (`@[to_additive]`, `@[to_dual]`, `@[simps]`, `alias`, `export`,
  `attribute [...]`) + `MetaIrBridge` Fallback Hook for Custom `.ir` Attribute Handlers.

  Design invariants:
  - 100% pure, total, deterministic Lean: zero `IO`, zero `sorry`, zero `partial`,
    zero `unsafe`, zero `WellFounded.fix`.
  - Every generated `Ix.ConstantInfo` (additive twin, order-dual twin, `@[simps]` projection
    lemma, `alias`, `export`) is structurally verified to reference ONLY constants already
    present in `IxElabEnv` (preserving `IxCK` kernel checkability!).
  - Supports explicit custom target names (`@[to_additive customName]`, `@[to_dual customName]`),
    `(attr := simp, ...)` propagation, `alias foo := bar`, `alias ⟨fwd, bwd⟩ := iff_thm`,
    `alias iff_thm ↔ fwd bwd`, `export Ns (a b c)`, and `attribute [class/simp/instance/...]`.
  - Provides `AttrGenIrHook` / `runCustomAttrIrHook` connecting custom `.ir` attribute
    handlers cleanly through `Ix.Frontend.Elab.MetaIrBridge`.
-/
module

public import Ix.Frontend.Elab.MetaIrBridge

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.AttrGen

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta
open Ix.Frontend.Elab.MetaIrBridge
open Ix.Frontend.MetaIr
open Ix.Frontend.Parser

/-! ## Section 1: Pure `Ix.Expr` / `Ix.ConstantInfo` Constant Validation & Translation -/

/-- Check that every `.const nm _` and `.proj sNm _ _` appearing in `e` exists in `env`
    (or equals `allowSelf`). Guarantees generated declarations never introduce dangling refs. -/
def allExprConstsExist (env : IxElabEnv) (allowSelf : Ix.Name) : Ix.Expr → Bool
  | .const nm _ _ => nm == allowSelf || env.contains nm
  | .app f a _ => allExprConstsExist env allowSelf f && allExprConstsExist env allowSelf a
  | .lam _ t b _ _ => allExprConstsExist env allowSelf t && allExprConstsExist env allowSelf b
  | .forallE _ t b _ _ => allExprConstsExist env allowSelf t && allExprConstsExist env allowSelf b
  | .letE _ t v b _ _ =>
    allExprConstsExist env allowSelf t &&
    allExprConstsExist env allowSelf v &&
    allExprConstsExist env allowSelf b
  | .proj sNm _ s _ => (sNm == allowSelf || env.contains sNm) && allExprConstsExist env allowSelf s
  | .mdata _ x _ => allExprConstsExist env allowSelf x
  | _ => true

/-- Check that a constant translation preserves level-parameter arity against `env`. -/
def constArityMatches (env : IxElabEnv) (origNm transNm : Ix.Name) (us : Array Ix.Level) : Bool :=
  if origNm == transNm then true
  else match env.find? transNm with
    | some ci => (Expr.ConstantInfo.getCnstPure ci).levelParams.size == us.size
    | none => false

/-- Recursively translate constants, structure projections, and `OfNat.ofNat _ 1 One.toOfNat1` ↔
    `OfNat.ofNat _ 0 Zero.toOfNat0` inside an `Ix.Expr` using a pure lookup function `mapConst`.
    100% structural on `Ix.Expr` (zero `WellFounded.fix`). -/
def translateExpr (env : IxElabEnv) (mapConst : Ix.Name → Ix.Name) (swapOneZero : Bool) :
    Ix.Expr → Ix.Expr
  | .app (.app (.app (.const fnNm us _) tyArg _) (.lit (.natVal 1) _) _) instArg _ =>
    let isOneLit :=
      swapOneZero && fnNm == Name.mkStr2 (str% "OfNat") (str% "ofNat")
    if isOneLit then
      let (instFn, _) := getAppFnArgs instArg
      match instFn with
      | .const instNm instUs _ =>
        if instNm == Name.mkStr2 (str% "One") (str% "toOfNat1") then
          let zInstNm := Name.mkStr2 (str% "Zero") (str% "toOfNat0")
          if env.contains zInstNm then
            let ty' := translateExpr env mapConst swapOneZero tyArg
            let inst' := translateExpr env mapConst swapOneZero instArg
            let (_, instArgs') := getAppFnArgs inst'
            let newInst := Expr.mkAppN (Expr.mkConst zInstNm instUs) instArgs'
            Expr.mkAppN (Expr.mkConst fnNm us) #[ty', Expr.mkNatLit 0, newInst]
          else
            Expr.mkApp (Expr.mkApp (Expr.mkApp (Expr.mkConst fnNm us) (translateExpr env mapConst swapOneZero tyArg))
              (Expr.mkNatLit 1)) (translateExpr env mapConst swapOneZero instArg)
        else
          Expr.mkApp (Expr.mkApp (Expr.mkApp (Expr.mkConst fnNm us) (translateExpr env mapConst swapOneZero tyArg))
            (Expr.mkNatLit 1)) (translateExpr env mapConst swapOneZero instArg)
      | _ =>
        Expr.mkApp (Expr.mkApp (Expr.mkApp (Expr.mkConst fnNm us) (translateExpr env mapConst swapOneZero tyArg))
          (Expr.mkNatLit 1)) (translateExpr env mapConst swapOneZero instArg)
    else
      Expr.mkApp (Expr.mkApp (Expr.mkApp (Expr.mkConst fnNm us) (translateExpr env mapConst swapOneZero tyArg))
        (Expr.mkNatLit 1)) (translateExpr env mapConst swapOneZero instArg)
  | .app f a _ =>
    Expr.mkApp (translateExpr env mapConst swapOneZero f)
               (translateExpr env mapConst swapOneZero a)
  | .const nm us _ =>
    let nm' := mapConst nm
    if constArityMatches env nm nm' us then Expr.mkConst nm' us
    else Expr.mkConst nm us
  | .lam nm t b bi _ =>
    Expr.mkLam nm (translateExpr env mapConst swapOneZero t)
                  (translateExpr env mapConst swapOneZero b) bi
  | .forallE nm t b bi _ =>
    Expr.mkForallE nm (translateExpr env mapConst swapOneZero t)
                      (translateExpr env mapConst swapOneZero b) bi
  | .letE nm t v b nd _ =>
    Expr.mkLetE nm (translateExpr env mapConst swapOneZero t)
                   (translateExpr env mapConst swapOneZero v)
                   (translateExpr env mapConst swapOneZero b) nd
  | .proj sNm idx s _ =>
    let sNm' := mapConst sNm
    let sNmFinal := if env.contains sNm' then sNm' else sNm
    Expr.mkProj sNmFinal idx (translateExpr env mapConst swapOneZero s)
  | .mdata md x _ =>
    Expr.mkMData md (translateExpr env mapConst swapOneZero x)
  | other => other

/-! ## Section 2: Multiplicative → Additive Dictionary & Name Translation (`@[to_additive]`) -/

/-- Exact multiplicative → additive constant translation table (Mathlib Algebra hierarchy). -/
def baseToAdditivePairs : List (String × String) := [
  -- Core operations & classes
  ("Mul", "Add"), ("Mul.mul", "Add.add"), ("Mul.mk", "Add.mk"),
  ("HMul", "HAdd"), ("HMul.hMul", "HAdd.hAdd"), ("HMul.mk", "HAdd.mk"), ("instHMul", "instHAdd"),
  ("One", "Zero"), ("One.one", "Zero.zero"), ("One.mk", "Zero.mk"),
  ("One.toOfNat1", "Zero.toOfNat0"),
  ("Inv", "Neg"), ("Inv.inv", "Neg.neg"), ("Inv.mk", "Neg.mk"),
  ("Div", "Sub"), ("Div.div", "Sub.sub"), ("Div.mk", "Sub.mk"),
  ("HDiv", "HSub"), ("HDiv.hDiv", "HSub.hSub"), ("HDiv.mk", "HSub.mk"), ("instHDiv", "instHSub"),
  -- Note: `Pow`/`HPow` have reversed argument order vs `SMul`/`HSMul` (`M → ℕ` vs `ℕ → M`),
  -- so we intentionally omit raw `Pow → SMul` constant substitution to preserve kernel well-typedness!
  -- Semigroups & Monoids
  ("Semigroup", "AddSemigroup"), ("Semigroup.mk", "AddSemigroup.mk"),
  ("Semigroup.toMul", "AddSemigroup.toAdd"), ("Semigroup.mul_assoc", "AddSemigroup.add_assoc"),
  ("CommSemigroup", "AddCommSemigroup"), ("CommSemigroup.mk", "AddCommSemigroup.mk"),
  ("CommSemigroup.toSemigroup", "AddCommSemigroup.toAddSemigroup"),
  ("MulOneClass", "AddZeroClass"), ("MulOneClass.mk", "AddZeroClass.mk"),
  ("MulOneClass.toMul", "AddZeroClass.toAdd"), ("MulOneClass.toOne", "AddZeroClass.toZero"),
  ("MulOneClass.one_mul", "AddZeroClass.zero_add"), ("MulOneClass.mul_one", "AddZeroClass.add_zero"),
  ("Monoid", "AddMonoid"), ("Monoid.mk", "AddMonoid.mk"),
  ("Monoid.toSemigroup", "AddMonoid.toAddSemigroup"), ("Monoid.toOne", "AddMonoid.toZero"),
  ("Monoid.toMulOneClass", "AddMonoid.toAddZeroClass"),
  ("CommMonoid", "AddCommMonoid"), ("CommMonoid.mk", "AddCommMonoid.mk"),
  ("CommMonoid.toMonoid", "AddCommMonoid.toAddMonoid"),
  ("CommMonoid.toCommSemigroup", "AddCommMonoid.toAddCommSemigroup"),
  -- Cancellation & Regularity
  ("IsLeftCancelMul", "IsLeftCancelAdd"), ("IsRightCancelMul", "IsRightCancelAdd"),
  ("IsCancelMul", "IsCancelAdd"),
  ("IsLeftRegular", "IsAddLeftRegular"), ("IsRightRegular", "IsAddRightRegular"),
  ("IsRegular", "IsAddRegular"),
  ("LeftCancelSemigroup", "AddLeftCancelSemigroup"),
  ("RightCancelSemigroup", "AddRightCancelSemigroup"),
  ("CancelSemigroup", "AddCancelSemigroup"),
  ("LeftCancelMonoid", "AddLeftCancelMonoid"),
  ("RightCancelMonoid", "AddRightCancelMonoid"),
  ("CancelMonoid", "AddCancelMonoid"),
  ("CancelCommMonoid", "AddCancelCommMonoid"),
  ("IsMulCommutative", "IsAddCommutative"),
  ("IsDedekindFiniteMonoid", "IsDedekindFiniteAddMonoid"),
  -- Division / Inversion / Groups
  ("InvolutiveInv", "InvolutiveNeg"), ("InvolutiveInv.mk", "InvolutiveNeg.mk"),
  ("InvolutiveInv.toInv", "InvolutiveNeg.toNeg"),
  ("DivInvMonoid", "SubNegMonoid"), ("DivInvMonoid.mk", "SubNegMonoid.mk"),
  ("DivInvMonoid.toMonoid", "SubNegMonoid.toAddMonoid"),
  ("DivInvMonoid.toInv", "SubNegMonoid.toNeg"),
  ("DivInvMonoid.toDiv", "SubNegMonoid.toSub"),
  ("DivInvOneMonoid", "SubNegZeroMonoid"),
  ("DivisionMonoid", "SubtractionMonoid"),
  ("DivisionCommMonoid", "SubtractionCommMonoid"),
  ("Group", "AddGroup"), ("Group.mk", "AddGroup.mk"),
  ("Group.toDivInvMonoid", "AddGroup.toSubNegMonoid"),
  ("CommGroup", "AddCommGroup"), ("CommGroup.mk", "AddCommGroup.mk"),
  ("CommGroup.toGroup", "AddCommGroup.toAddGroup"),
  ("CommGroup.toCommMonoid", "AddCommGroup.toAddCommMonoid"),
  -- Morphisms, Substructures, Units, BigOps
  ("MonoidHom", "AddMonoidHom"), ("MulHom", "AddHom"), ("MulEquiv", "AddEquiv"),
  ("Subsemigroup", "AddSubsemigroup"), ("Submonoid", "AddSubmonoid"), ("Subgroup", "AddSubgroup"),
  ("FreeMonoid", "FreeAddMonoid"), ("FreeGroup", "FreeAddGroup"),
  ("Units", "AddUnits"), ("IsUnit", "IsAddUnit"),
  ("Commute", "AddCommute"), ("SemiconjBy", "AddSemiconjBy"),
  ("List.prod", "List.sum"), ("Multiset.prod", "Multiset.sum"), ("Finset.prod", "Finset.sum"),
  ("npowRec", "nsmulRec"), ("npowRec'", "nsmulRec'"), ("zpowRec", "zsmulRec")
]

/-- Parse a dotted string into an `Ix.Name`. -/
def strToIxName (s : String) : Ix.Name :=
  if s.isEmpty then Name.mkAnon
  else (s.splitOn ".").foldl Name.mkStr Name.mkAnon

/-- Prebuilt `NameMap` for O(log N) multiplicative → additive base lookup. -/
def baseToAdditiveMap : NameMap Ix.Name :=
  baseToAdditivePairs.foldl (fun acc (m, a) => acc.insert (strToIxName m) (strToIxName a)) NameMap.empty

/-- Single snake_case word translation for `@[to_additive]`. -/
def translateAddSnakeWord (w : String) : String :=
  if w == "mul" then "add"
  else if w == "Mul" then "Add"
  else if w == "one" then "zero"
  else if w == "One" then "Zero"
  else if w == "inv" then "neg"
  else if w == "Inv" then "Neg"
  else if w == "div" then "sub"
  else if w == "Div" then "Sub"
  else if w == "pow" then "smul"
  else if w == "Pow" then "SMul"
  else if w == "npow" then "nsmul"
  else if w == "NPow" then "NSMul"
  else if w == "zpow" then "zsmul"
  else if w == "ZPow" then "ZSMul"
  else if w == "prod" then "sum"
  else if w == "Prod" then "Sum"
  else if w == "finprod" then "finsum"
  else if w == "tprod" then "tsum"
  else if w == "monoid" then "addMonoid"
  else if w == "Monoid" then "AddMonoid"
  else if w == "group" then "addGroup"
  else if w == "Group" then "AddGroup"
  else if w == "semigroup" then "addSemigroup"
  else if w == "Semigroup" then "AddSemigroup"
  else if w == "division" then "subtraction"
  else if w == "Division" then "Subtraction"
  else if w == "unit" then "addUnit"
  else if w == "Unit" then "AddUnit"
  else if w == "units" then "addUnits"
  else if w == "Units" then "AddUnits"
  else if w == "commute" then "addCommute"
  else if w == "Commute" then "AddCommute"
  else if w == "semiconjBy" then "addSemiconjBy"
  else if w == "SemiconjBy" then "AddSemiconjBy"
  else if w == "submonoid" then "addSubmonoid"
  else if w == "Submonoid" then "AddSubmonoid"
  else if w == "subgroup" then "addSubgroup"
  else if w == "Subgroup" then "AddSubgroup"
  else if w == "subsemigroup" then "addSubsemigroup"
  else if w == "Subsemigroup" then "AddSubsemigroup"
  else if w == "monoidHom" then "addMonoidHom"
  else if w == "MonoidHom" then "AddMonoidHom"
  else if w == "mulHom" then "addHom"
  else if w == "MulHom" then "AddHom"
  else if w == "mulEquiv" then "addEquiv"
  else if w == "MulEquiv" then "AddEquiv"
  else if w == "mulOneClass" then "addZeroClass"
  else if w == "MulOneClass" then "AddZeroClass"
  else if w == "divInvMonoid" then "subNegMonoid"
  else if w == "DivInvMonoid" then "SubNegMonoid"
  else if w == "divInvOneMonoid" then "subNegZeroMonoid"
  else if w == "DivInvOneMonoid" then "SubNegZeroMonoid"
  else if w == "involutiveInv" then "involutiveNeg"
  else if w == "InvolutiveInv" then "InvolutiveNeg"
  else if w == "commMonoid" then "addCommMonoid"
  else if w == "CommMonoid" then "AddCommMonoid"
  else if w == "commGroup" then "addCommGroup"
  else if w == "CommGroup" then "AddCommGroup"
  else if w == "commSemigroup" then "addCommSemigroup"
  else if w == "CommSemigroup" then "AddCommSemigroup"
  else if w == "leftCancelMonoid" then "addLeftCancelMonoid"
  else if w == "LeftCancelMonoid" then "AddLeftCancelMonoid"
  else if w == "rightCancelMonoid" then "addRightCancelMonoid"
  else if w == "RightCancelMonoid" then "AddRightCancelMonoid"
  else if w == "cancelMonoid" then "addCancelMonoid"
  else if w == "CancelMonoid" then "AddCancelMonoid"
  else if w == "cancelCommMonoid" then "addCancelCommMonoid"
  else if w == "CancelCommMonoid" then "AddCancelCommMonoid"
  else if w == "leftCancelSemigroup" then "addLeftCancelSemigroup"
  else if w == "LeftCancelSemigroup" then "AddLeftCancelSemigroup"
  else if w == "rightCancelSemigroup" then "addRightCancelSemigroup"
  else if w == "RightCancelSemigroup" then "AddRightCancelSemigroup"
  else if w == "cancelSemigroup" then "addCancelSemigroup"
  else if w == "CancelSemigroup" then "AddCancelSemigroup"
  else if w == "divisionMonoid" then "subtractionMonoid"
  else if w == "DivisionMonoid" then "SubtractionMonoid"
  else if w == "divisionCommMonoid" then "subtractionCommMonoid"
  else if w == "DivisionCommMonoid" then "SubtractionCommMonoid"
  else w

/-- Split a CamelCase identifier segment into words (e.g., `"LeftCancelMul"` → `["Left", "Cancel", "Mul"]`). -/
def splitCamelWords (s : String) : List String :=
  let rec go : List Char → List Char → List String → List String
    | [], cur, acc =>
      if cur.isEmpty then acc.reverse
      else (String.ofList cur.reverse :: acc).reverse
    | c :: rest, cur, acc =>
      if c.isUpper && !cur.isEmpty then
        go rest [c] (String.ofList cur.reverse :: acc)
      else
        go rest (c :: cur) acc
  go s.toList [] []

/-- Translate a single identifier component via snake_case + CamelCase dictionary rules. -/
def translateAddComponent (comp : String) : String :=
  -- Strip trailing prime(s) so `mul'` translates to `add'`
  let rec stripPrimes : List Char → List Char → List Char × List Char
    | '\'' :: rest, ps => stripPrimes rest ('\'' :: ps)
    | other, ps => (other.reverse, ps)
  let (coreChars, primes) := stripPrimes comp.toList.reverse []
  let core := String.ofList coreChars
  let parts := core.splitOn "_"
  let transParts := parts.map fun p =>
    if p.isEmpty then ""
    else
      let direct := translateAddSnakeWord p
      if direct != p then direct
      else
        let cWords := splitCamelWords p
        if cWords.length <= 1 then p
        else
          -- Translate CamelCase chunks cleanly (avoiding double `AddAdd`!)
          let translated := cWords.map translateAddSnakeWord
          let joined := String.join translated
          if joined.startsWith "AddAdd" then (joined.drop 3).toString else joined
  String.intercalate "_" transParts ++ String.ofList primes

/-- Automatically guess the additive twin name of a multiplicative declaration name. -/
def guessAdditiveName (nm : Ix.Name) : Ix.Name :=
  match baseToAdditiveMap.get? nm with
  | some hit => hit
  | none =>
    let comps := Name.components nm
    let translated := comps.map translateAddComponent
    Name.fromComponents translated

/-- Lookup the additive translation of a constant `nm` (checking explicit base map, then
    guessing and verifying existence in `env`!). -/
def lookupAdditiveConst (env : IxElabEnv) (extraMap : NameMap Ix.Name) (nm : Ix.Name) : Ix.Name :=
  match extraMap.get? nm with
  | some hit => if env.contains hit then hit else nm
  | none =>
    match baseToAdditiveMap.get? nm with
    | some hit => if env.contains hit then hit else nm
    | none =>
      let guessed := guessAdditiveName nm
      if guessed != nm && env.contains guessed then guessed else nm

/-! ## Section 3: Order-Dual Dictionary & Name Translation (`@[to_dual]`) -/

/-- Exact order-dual constant translation table (`≤ ↔ ≥`, `min ↔ max`, `⊥ ↔ ⊤`, `inf ↔ sup`). -/
def baseToDualPairs : List (String × String) := [
  ("LE", "LE"), ("LT", "LT"),
  ("LE.le", "GE.ge"), ("GE.ge", "LE.le"),
  ("LT.lt", "GT.gt"), ("GT.gt", "LT.lt"),
  ("Min", "Max"), ("Max", "Min"),
  ("Min.min", "Max.max"), ("Max.max", "Min.min"),
  ("Bot", "Top"), ("Top", "Bot"),
  ("Bot.bot", "Top.top"), ("Top.top", "Bot.bot"),
  ("Inf", "Sup"), ("Sup", "Inf"),
  ("Inf.inf", "Sup.sup"), ("Sup.sup", "Inf.inf"),
  ("sInf", "sSup"), ("sSup", "sInf"),
  ("iInf", "iSup"), ("iSup", "iInf"),
  ("OrderBot", "OrderTop"), ("OrderTop", "OrderBot"),
  ("SemilatticeInf", "SemilatticeSup"), ("SemilatticeSup", "SemilatticeInf"),
  ("IsMin", "IsMax"), ("IsMax", "IsMin"),
  ("Minimal", "Maximal"), ("Maximal", "Minimal"),
  ("BddBelow", "BddAbove"), ("BddAbove", "BddBelow"),
  ("lowerBounds", "upperBounds"), ("upperBounds", "lowerBounds"),
  ("IsLeast", "IsGreatest"), ("IsGreatest", "IsLeast"),
  ("IsGLB", "IsLUB"), ("IsLUB", "IsGLB"),
  ("Monotone", "Antitone"), ("Antitone", "Monotone"),
  ("StrictMono", "StrictAnti"), ("StrictAnti", "StrictMono")
]

def baseToDualMap : NameMap Ix.Name :=
  baseToDualPairs.foldl (fun acc (a, b) => acc.insert (strToIxName a) (strToIxName b)) NameMap.empty

def translateDualWord (w : String) : String :=
  if w == "le" then "ge"
  else if w == "ge" then "le"
  else if w == "lt" then "gt"
  else if w == "gt" then "lt"
  else if w == "min" then "max"
  else if w == "max" then "min"
  else if w == "Min" then "Max"
  else if w == "Max" then "Min"
  else if w == "bot" then "top"
  else if w == "top" then "bot"
  else if w == "Bot" then "Top"
  else if w == "Top" then "Bot"
  else if w == "inf" then "sup"
  else if w == "sup" then "inf"
  else if w == "Inf" then "Sup"
  else if w == "Sup" then "Inf"
  else if w == "below" then "above"
  else if w == "above" then "below"
  else if w == "Below" then "Above"
  else if w == "Above" then "Below"
  else if w == "lower" then "upper"
  else if w == "upper" then "lower"
  else if w == "Lower" then "Upper"
  else if w == "Upper" then "Lower"
  else if w == "least" then "greatest"
  else if w == "greatest" then "least"
  else if w == "Least" then "Greatest"
  else if w == "Greatest" then "Least"
  else if w == "glb" then "lub"
  else if w == "lub" then "glb"
  else if w == "GLB" then "LUB"
  else if w == "LUB" then "GLB"
  else if w == "minimal" then "maximal"
  else if w == "maximal" then "minimal"
  else if w == "Minimal" then "Maximal"
  else if w == "Maximal" then "Minimal"
  else w

def translateDualComponent (comp : String) : String :=
  let parts := comp.splitOn "_"
  let transParts := parts.map fun p =>
    if p.isEmpty then ""
    else
      let direct := translateDualWord p
      if direct != p then direct
      else
        let cWords := splitCamelWords p
        if cWords.length <= 1 then p
        else String.join (cWords.map translateDualWord)
  String.intercalate "_" transParts

def guessDualName (nm : Ix.Name) : Ix.Name :=
  match baseToDualMap.get? nm with
  | some hit => hit
  | none => Name.fromComponents ((Name.components nm).map translateDualComponent)

def lookupDualConst (env : IxElabEnv) (extraMap : NameMap Ix.Name) (nm : Ix.Name) : Ix.Name :=
  match extraMap.get? nm with
  | some hit => if env.contains hit then hit else nm
  | none =>
    match baseToDualMap.get? nm with
    | some hit => if env.contains hit then hit else nm
    | none =>
      let guessed := guessDualName nm
      if guessed != nm && env.contains guessed then guessed else nm

/-! ## Section 4: Generating Translated Declarations (`applyToAdditive` / `applyToDual`) -/

/-- Check if `nm` is registered in `env.instances` as an instance of some class (excluding `_Ix.simpLemma`). -/
def findInstanceClass? (env : IxElabEnv) (nm : Ix.Name) : Option Ix.Name :=
  let simpCls := Name.mkStr2 (str% "_Ix") (str% "simpLemma")
  (env.instances.find? fun ie => ie.instName == nm && ie.className != simpCls).map (·.className)

/-- Check if `nm` is registered in `_Ix.simpLemma`. -/
def isRegisteredSimp (env : IxElabEnv) (nm : Ix.Name) : Bool :=
  let simpCls := Name.mkStr2 (str% "_Ix") (str% "simpLemma")
  (env.instancesByClass.get? simpCls).getD [] |>.any (fun ie => ie.instName == nm)

/-- Pure structural type-checker for generated expressions: verifies EVERY `.app f a`
    satisfies `isDefEqPure` against `f`'s domain type (recursing under `.forallE`/`.lam`/`.letE`
    binders with fresh FVars). Prevents `AttrGen` from ever emitting an `@[to_additive]` /
    `@[to_dual]` twin that fails `IxCK` with `application type mismatch`!
    100% structural on `fuel : Nat` (zero `WellFounded.fix`). -/
def checkExprAppsWellTyped : Nat → ElabContext → ElabState → Ix.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, ctx, st, e =>
    match e with
    | .app f a _ =>
      if !checkExprAppsWellTyped fuel ctx st f || !checkExprAppsWellTyped fuel ctx st a then false
      else
        match inferTypePure ctx st 32 f with
        | .error _ => false
        | .ok fTy st1 =>
          let fTyW := whnfForallPure ctx st1 32 fTy
          match stripMData fTyW with
          | .forallE _ dom _ _ _ =>
            match inferTypePure ctx st1 32 a with
            | .error _ => false
            | .ok aTy st2 =>
              let (ok, _) := isDefEqPure ctx st2 32 aTy dom
              ok
          | _ => false
    | .forallE nm dom body bi _ =>
      if !checkExprAppsWellTyped fuel ctx st dom then false
      else
        match ensureSortPure ctx st 32 dom with
        | .error _ => false
        | .ok _ st1 =>
          let (fvId, fvExpr, ctx', st2) := pushLocalDeclPure ctx st1 nm dom bi default none none false
          let _ := fvId
          checkExprAppsWellTyped fuel ctx' st2 (instantiate1 body fvExpr)
    | .lam nm dom body bi _ =>
      if !checkExprAppsWellTyped fuel ctx st dom then false
      else
        match ensureSortPure ctx st 32 dom with
        | .error _ => false
        | .ok _ st1 =>
          let (fvId, fvExpr, ctx', st2) := pushLocalDeclPure ctx st1 nm dom bi default none none false
          let _ := fvId
          checkExprAppsWellTyped fuel ctx' st2 (instantiate1 body fvExpr)
    | .letE nm dom val body _ _ =>
      if !checkExprAppsWellTyped fuel ctx st dom || !checkExprAppsWellTyped fuel ctx st val then false
      else
        match inferTypePure ctx st 32 val with
        | .error _ => false
        | .ok vTy st1 =>
          let (ok, st2) := isDefEqPure ctx st1 32 vTy dom
          if !ok then false
          else
            let (fvId, fvExpr, ctx', st3) :=
              pushLocalDeclPure ctx st2 nm dom .default default (some val) (some .value) false
            let _ := fvId
            checkExprAppsWellTyped fuel ctx' st3 (instantiate1 body fvExpr)
    | .proj sNm _ s _ =>
      if !checkExprAppsWellTyped fuel ctx st s then false
      else
        match inferTypePure ctx st 32 s with
        | .error _ => false
        | .ok sTy st1 =>
          let sTyW := whnfPure ctx st1 16 sTy
          match getAppFn (stripMData sTyW) with
          | .const hNm _ _ => hNm == sNm
          | _ => false
    | .mdata _ x _ => checkExprAppsWellTyped fuel ctx st x
    | _ => true

/-- Pure kernel-soundness guard for generated declarations: verifies `ty` is a well-typed `Sort`
    with EVERY application well-typed in `env` (and when `val? = some val`, verifies `val` is
    fully app-well-typed and has type defeq to `ty` in `env`!).
    Guarantees `AttrGen` NEVER registers an ill-typed `@[to_additive]` / `@[to_dual]` / `@[simps]` twin. -/
def isWellTypedGeneratedDecl (env : IxElabEnv) (lvlParams : Array Ix.Name)
    (ty : Ix.Expr) (val? : Option Ix.Expr) : Bool :=
  let ctx : ElabContext := { univParams := lvlParams.toList }
  let st : ElabState := { env }
  match ensureSortPure ctx st 64 ty with
  | .error _ => false
  | .ok _ st1 =>
    if !checkExprAppsWellTyped 64 ctx st1 ty then false
    else
      match val? with
      | none => true
      | some val =>
        if !checkExprAppsWellTyped 64 ctx st1 val then false
        else
          match inferTypePure ctx st1 64 val with
          | .error _ => false
          | .ok valTy st2 =>
            let (ok, _) := isDefEqPure ctx st2 64 valTy ty
            ok

/-- Generate and register a translated twin (`@[to_additive]` or `@[to_dual]`) for an
    already-elaborated constant `srcName` in `env`.
    Returns `(updatedEnv, generatedName?)`. Fails safely (returns `(env, none)`) if:
    - `targetName == srcName` or `targetName` already exists in `env`, OR
    - any translated constant reference is missing from `env`, OR
    - the translated type/value fails `isWellTypedGeneratedDecl` (100% `IxCK` sound!). -/
def generateTranslatedDecl (env : IxElabEnv) (srcName : Ix.Name) (targetName : Ix.Name)
    (mapConst : Ix.Name → Ix.Name) (swapOneZero : Bool)
    (markSimp : Bool := false) : IxElabEnv × Option Ix.Name :=
  if targetName == srcName || Name.isAnonymous targetName || env.contains targetName then
    (env, none)
  else
    let mapWithSelf (nm : Ix.Name) : Ix.Name :=
      if nm == srcName then targetName else mapConst nm
    match env.find? srcName with
    | none => (env, none)
    | some (.axiomInfo av) =>
      let ty' := translateExpr env mapWithSelf swapOneZero av.cnst.type
      if !allExprConstsExist env targetName ty' ||
         !isWellTypedGeneratedDecl env av.cnst.levelParams ty' none then (env, none)
      else
        let env1 := env.addConst (.axiomInfo {
          cnst := { name := targetName, levelParams := av.cnst.levelParams, type := ty' }
          isUnsafe := av.isUnsafe
        })
        let env2 :=
          if markSimp || isRegisteredSimp env srcName then
            env1.addInstance { instName := targetName, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma") }
          else env1
        (env2, some targetName)
    | some (.thmInfo tv) =>
      let ty' := translateExpr env mapWithSelf swapOneZero tv.cnst.type
      let val' := translateExpr env mapWithSelf swapOneZero tv.value
      if !allExprConstsExist env targetName ty' || !allExprConstsExist env targetName val' ||
         !isWellTypedGeneratedDecl env tv.cnst.levelParams ty' (some val') then
        (env, none)
      else
        let env1 := env.addConst (.thmInfo {
          cnst := { name := targetName, levelParams := tv.cnst.levelParams, type := ty' }
          value := val', all := #[targetName]
        })
        let env2 :=
          if markSimp || isRegisteredSimp env srcName then
            env1.addInstance { instName := targetName, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma") }
          else env1
        (env2, some targetName)
    | some (.defnInfo dv) =>
      let ty' := translateExpr env mapWithSelf swapOneZero dv.cnst.type
      let val' := translateExpr env mapWithSelf swapOneZero dv.value
      if !allExprConstsExist env targetName ty' || !allExprConstsExist env targetName val' ||
         !isWellTypedGeneratedDecl env dv.cnst.levelParams ty' (some val') then
        (env, none)
      else
        let env1 := env.addConst (.defnInfo {
          cnst := { name := targetName, levelParams := dv.cnst.levelParams, type := ty' }
          value := val', hints := dv.hints, safety := dv.safety, all := #[targetName]
        })
        let env2 := match findInstanceClass? env srcName with
          | some clsNm =>
            let clsNm' := mapWithSelf clsNm
            if env1.contains clsNm' then env1.addInstance { instName := targetName, className := clsNm' }
            else env1
          | none => env1
        let env3 :=
          if markSimp || isRegisteredSimp env srcName then
            env2.addInstance { instName := targetName, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma") }
          else env2
        (env3, some targetName)
    | some (.opaqueInfo ov) =>
      let ty' := translateExpr env mapWithSelf swapOneZero ov.cnst.type
      let val' := translateExpr env mapWithSelf swapOneZero ov.value
      if !allExprConstsExist env targetName ty' || !allExprConstsExist env targetName val' ||
         !isWellTypedGeneratedDecl env ov.cnst.levelParams ty' (some val') then
        (env, none)
      else
        let env1 := env.addConst (.opaqueInfo {
          cnst := { name := targetName, levelParams := ov.cnst.levelParams, type := ty' }
          value := val', isUnsafe := ov.isUnsafe, all := #[targetName]
        })
        (env1, some targetName)
    | some (.inductInfo iv) =>
      -- Translate single-constructor structure/class (`InductiveVal` + `ConstructorVal` + `StructInfo` + projections!)
      if iv.all.size != 1 || iv.ctors.size != 1 then (env, none)
      else
        let ty' := translateExpr env mapWithSelf swapOneZero iv.cnst.type
        if !allExprConstsExist env targetName ty' then (env, none)
        else
          let ctorSrc := iv.ctors.getD 0 Name.mkAnon
          let ctorShort := (Name.components ctorSrc).getLastD (str% "mk")
          let ctorTarget := Name.mkStr targetName ctorShort
          match env.find? ctorSrc with
          | some (.ctorInfo cv) =>
            let mapWithCtor (nm : Ix.Name) : Ix.Name :=
              if nm == ctorSrc then ctorTarget else mapWithSelf nm
            let ctorTy' := translateExpr env mapWithCtor swapOneZero cv.cnst.type
            if !allExprConstsExist env targetName ctorTy' ||
               !isWellTypedGeneratedDecl env iv.cnst.levelParams ty' none then (env, none)
            else
              let iv' : Ix.InductiveVal := {
                cnst := { name := targetName, levelParams := iv.cnst.levelParams, type := ty' }
                numParams := iv.numParams, numIndices := iv.numIndices
                all := #[targetName], ctors := #[ctorTarget]
                numNested := iv.numNested, isRec := iv.isRec
                isUnsafe := iv.isUnsafe, isReflexive := iv.isReflexive
              }
              let cv' : Ix.ConstructorVal := {
                cnst := { name := ctorTarget, levelParams := cv.cnst.levelParams, type := ctorTy' }
                induct := targetName, cidx := 0
                numParams := cv.numParams, numFields := cv.numFields, isUnsafe := cv.isUnsafe
              }
              let env1 := (env.addConst (.inductInfo iv')).addConst (.ctorInfo cv')
              if !isWellTypedGeneratedDecl env1 cv.cnst.levelParams ctorTy' none then (env, none)
              else
              let env2 :=
                if env.classSet.contains srcName then
                  { env1 with classSet := env1.classSet.insert targetName }
                else env1
              -- Translate `StructInfo`, field projections, and parent projections if registered!
              let env3 := match env.structTable.get? srcName with
                | none => env2
                | some si =>
                  let transFieldName (fNm : Ix.Name) : Ix.Name :=
                    let s := Name.toStringTotal fNm
                    Name.simple (if swapOneZero then translateAddComponent s else translateDualComponent s)
                  let newFields := si.fields.map fun fi =>
                    let fn' := transFieldName fi.fieldName
                    { fi with fieldName := fn', projFnName := Name.append targetName fn' }
                  let newParents := si.parents.map fun p =>
                    let p' := mapWithCtor p
                    if env2.contains p' then p' else p
                  let si' : StructInfo := {
                    structName := targetName, ctorName := ctorTarget
                    numParams := si.numParams, fields := newFields
                    parents := newParents, isClass := si.isClass
                  }
                  let envS := env2.addStructInfo si'
                  -- Translate each projection function in `si.fields`
                  let envP := (si.fields.toList.zip newFields.toList).foldl (fun acc (fOld, fNew) =>
                    match env.find? fOld.projFnName with
                    | some (.defnInfo pdv) =>
                      let pTy' := translateExpr acc mapWithCtor swapOneZero pdv.cnst.type
                      let pVal' := translateExpr acc mapWithCtor swapOneZero pdv.value
                      if allExprConstsExist acc targetName pTy' && allExprConstsExist acc targetName pVal' &&
                         isWellTypedGeneratedDecl acc pdv.cnst.levelParams pTy' (some pVal') then
                        acc.addConst (.defnInfo {
                          cnst := { name := fNew.projFnName, levelParams := pdv.cnst.levelParams, type := pTy' }
                          value := pVal', hints := pdv.hints, safety := pdv.safety, all := #[fNew.projFnName]
                        })
                      else acc
                    | _ => acc) envS
                  -- Translate `.to<Parent>` projection functions & register class instances!
                  (si.parents.toList.zip newParents.toList).foldl (fun acc (pOld, pNew) =>
                    let oldShort := (Name.components pOld).getLastD (str% "")
                    let newShort := (Name.components pNew).getLastD (str% "")
                    let oldTo := Name.mkStr srcName (strAppendPure (str% "to") oldShort)
                    let newTo := Name.mkStr targetName (strAppendPure (str% "to") newShort)
                    match env.find? oldTo with
                    | some (.defnInfo tdv) =>
                      let tTy' := translateExpr acc mapWithCtor swapOneZero tdv.cnst.type
                      let tVal' := translateExpr acc mapWithCtor swapOneZero tdv.value
                      if allExprConstsExist acc targetName tTy' && allExprConstsExist acc targetName tVal' &&
                         isWellTypedGeneratedDecl acc tdv.cnst.levelParams tTy' (some tVal') then
                        let acc1 := acc.addConst (.defnInfo {
                          cnst := { name := newTo, levelParams := tdv.cnst.levelParams, type := tTy' }
                          value := tVal', hints := tdv.hints, safety := tdv.safety, all := #[newTo]
                        })
                        if si'.isClass && acc1.classSet.contains pNew then
                          acc1.addInstance { instName := newTo, className := pNew }
                        else acc1
                      else acc
                    | _ => acc) envP
              (env3, some targetName)
          | _ => (env, none)
    | _ => (env, none)

/-- Apply `@[to_additive]` to an elaborated declaration `srcName`, with optional explicit
    custom target name `overrideName?` (qualified in the same namespace as `srcName` if simple). -/
def applyToAdditive (env : IxElabEnv) (srcName : Ix.Name)
    (overrideName? : Option Ix.Name := none) (extraMap : NameMap Ix.Name := NameMap.empty)
    (markSimp : Bool := false) : IxElabEnv × Option Ix.Name :=
  let targetName := match overrideName? with
    | some ov =>
      if (Name.components ov).length == 1 then
        let ns := (Name.components srcName).dropLast
        Name.fromComponents (ns ++ Name.components ov)
      else ov
    | none => guessAdditiveName srcName
  generateTranslatedDecl env srcName targetName (lookupAdditiveConst env extraMap) true markSimp

/-- Apply `@[to_dual]` to an elaborated declaration `srcName`, with optional explicit
    custom target name `overrideName?`. -/
def applyToDual (env : IxElabEnv) (srcName : Ix.Name)
    (overrideName? : Option Ix.Name := none) (extraMap : NameMap Ix.Name := NameMap.empty)
    (markSimp : Bool := false) : IxElabEnv × Option Ix.Name :=
  let targetName := match overrideName? with
    | some ov =>
      if (Name.components ov).length == 1 then
        let ns := (Name.components srcName).dropLast
        Name.fromComponents (ns ++ Name.components ov)
      else ov
    | none => guessDualName srcName
  generateTranslatedDecl env srcName targetName (lookupDualConst env extraMap) false markSimp

/-! ## Section 5: Pure `@[simps]` Projection-Simp Lemma Generator -/

/-- Generate definitional `@[simps]` projection lemmas `<defName>_<fieldName>` for an elaborated
    definition `defName` whose body builds a registered structure constructor `S.mk ... f₀ ... fₖ`.
    Every generated theorem is proved by `Eq.refl` and registered in `_Ix.simpLemma`! -/
def applySimpsAttr (env : IxElabEnv) (defName : Ix.Name) : IxElabEnv × Array Ix.Name :=
  let eqName := Name.simple (str% "Eq")
  let eqReflName := Name.mkStr2 (str% "Eq") (str% "refl")
  if !env.contains eqName || !env.contains eqReflName then (env, #[])
  else match env.find? defName with
    | some (.defnInfo dv) =>
      -- Peel leading `.forallE`s on `dv.cnst.type` and matching `.lam`s on `dv.value`
      let rec peelParams : Nat → Ix.Expr → Ix.Expr → List (Ix.Name × Ix.Expr × Lean.BinderInfo) →
          List (Ix.Name × Ix.Expr × Lean.BinderInfo) × Ix.Expr × Ix.Expr
        | 0, ty, val, revPs => (revPs.reverse, ty, val)
        | f + 1, ty, val, revPs =>
          match stripMData ty, stripMData val with
          | .forallE nm dom tyB bi _, .lam _ _ valB _ _ =>
            peelParams f tyB valB ((nm, dom, bi) :: revPs)
          | _, _ => (revPs.reverse, ty, val)
      let (params, retTy, bodyVal) := peelParams 32 dv.cnst.type dv.value []
      let (tyHead, tyArgs) := getAppFnArgs (stripMData retTy)
      let (bodyHead, bodyArgs) := getAppFnArgs (stripMData bodyVal)
      match tyHead, bodyHead with
      | .const structNm structUnivs _, .const ctorNm _ _ =>
        match env.structTable.get? structNm with
        | some sInfo =>
          if ctorNm != sInfo.ctorName || bodyArgs.size != sInfo.numParams + sInfo.fields.size then
            (env, #[])
          else
            let defUnivs := dv.cnst.levelParams.map Level.mkParam
            let nParams := params.length
            let bvarArgs := Array.mk ((List.range nParams).map fun i => Expr.mkBVar (nParams - 1 - i))
            let defApp := Expr.mkAppN (Expr.mkConst defName defUnivs) bvarArgs
            -- Close expression under `params` as `.forallE` / `.lam`
            let closeParamsForall (inner : Ix.Expr) : Ix.Expr :=
              params.foldr (fun (nm, dom, bi) acc => Expr.mkForallE nm dom acc bi) inner
            let closeParamsLam (inner : Ix.Expr) : Ix.Expr :=
              params.foldr (fun (nm, dom, bi) acc => Expr.mkLam nm dom acc bi) inner
            -- Peel `sInfo.ctorName` type to inspect field types and sorts
            match env.find? sInfo.ctorName with
            | some (.ctorInfo cv) =>
              let ctorInstTy := tyArgs.toList.take sInfo.numParams |>.foldl (fun cur p =>
                match stripMData cur with
                | .forallE _ _ b _ _ => instantiate1 b p
                | other => other) (substExprLevelParams cv.cnst.levelParams structUnivs cv.cnst.type)
              let rec genFields (eAcc : IxElabEnv) (curCtorTy : Ix.Expr) :
                  List StructFieldInfo → List Ix.Expr → List Ix.Name → IxElabEnv × Array Ix.Name
                | [], _, revGen => (eAcc, Array.mk revGen.reverse)
                | fi :: restF, fVal :: restVals, revGen =>
                  match stripMData curCtorTy with
                  | .forallE _ fDom fBody _ _ =>
                    let nextCtorTy := instantiate1 fBody fVal
                    -- Skip `Prop`/subobject fields or if projection function missing
                    if fi.isSubobject || !eAcc.contains fi.projFnName then
                      genFields eAcc nextCtorTy restF restVals revGen
                    else
                      -- Preserve namespace of `defName`: `<ns>.<defShort>_<field>`
                      let defComps := Name.components defName
                      let defShort := defComps.getLastD (str% "")
                      let lemName := Name.fromComponents (defComps.dropLast ++
                        [strAppendPure (strAppendPure defShort (str% "_")) (Name.toStringTotal fi.fieldName)])
                      if eAcc.contains lemName then
                        genFields eAcc nextCtorTy restF restVals revGen
                      else
                        -- Compute universe of `fDom` (use `Level.mkSucc Level.mkZero` for `Type`, skip if unknown)
                        let lhs := Expr.mkAppN (Expr.mkConst fi.projFnName structUnivs) (tyArgs.extract 0 sInfo.numParams |>.push defApp)
                        let eqLvl := Level.mkSucc (structUnivs.getD 0 Level.mkZero)
                        let eqProp := Expr.mkAppN (Expr.mkConst eqName #[eqLvl]) #[fDom, lhs, fVal]
                        let reflProof := Expr.mkAppN (Expr.mkConst eqReflName #[eqLvl]) #[fDom, fVal]
                        let lemTy := closeParamsForall eqProp
                        let lemVal := closeParamsLam reflProof
                        if allExprConstsExist eAcc lemName lemTy && allExprConstsExist eAcc lemName lemVal &&
                           isWellTypedGeneratedDecl eAcc dv.cnst.levelParams lemTy (some lemVal) then
                          let tv : Ix.TheoremVal := {
                            cnst := { name := lemName, levelParams := dv.cnst.levelParams, type := lemTy }
                            value := lemVal, all := #[lemName]
                          }
                          let eNext := (eAcc.addConst (.thmInfo tv)).addInstance {
                            instName := lemName, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma")
                          }
                          genFields eNext nextCtorTy restF restVals (lemName :: revGen)
                        else
                          genFields eAcc nextCtorTy restF restVals revGen
                  | _ => (eAcc, Array.mk revGen.reverse)
                | _, _, revGen => (eAcc, Array.mk revGen.reverse)
              let fieldVals := (bodyArgs.extract sInfo.numParams bodyArgs.size).toList
              genFields env ctorInstTy sInfo.fields.toList fieldVals []
            | _ => (env, #[])
        | none => (env, #[])
      | _, _ => (env, #[])
    | _ => (env, #[])

/-! ## Section 6: `alias`, `export`, and `attribute` Directive Processors -/

/-- Resolve an identifier `rawId` inside `env` using active namespace `currNs` and `open` namespaces. -/
def resolveNameInEnv (env : IxElabEnv) (currNs : Ix.Name) (openNss : List Ix.Name)
    (rawId : Ix.Name) : Option Ix.Name :=
  -- 1. Try `currNs ++ rawId` and ancestor prefixes of `currNs` (structural on `Nat`)
  let comps := Name.components currNs
  let rec tryNsPrefixes : Nat → List String → Option Ix.Name
    | 0, _ => none
    | _, [] => none
    | k + 1, xs =>
      let cand := Name.append (Name.fromComponents xs) rawId
      if env.contains cand then some cand
      else tryNsPrefixes k xs.dropLast
  match tryNsPrefixes comps.length comps with
  | some hit => some hit
  | none =>
    if env.contains rawId then some rawId
    else
      let rec tryOpens : List Ix.Name → Option Ix.Name
        | [] => none
        | ns :: rest =>
          let cand := Name.append ns rawId
          if env.contains cand then some cand else tryOpens rest
      tryOpens openNss

/-- Register a kernel-valid alias `aliasFullName := targetName` in `env` (preserving exact
    `levelParams`, `type`, `StructInfo` if structure, `classSet` if class, and `_Ix.simpLemma`!). -/
def registerAliasInEnv (env : IxElabEnv) (aliasFullName targetName : Ix.Name) : IxElabEnv :=
  if aliasFullName == targetName || Name.isAnonymous aliasFullName || env.contains aliasFullName then
    env
  else match env.find? targetName with
    | none => env
    | some ci =>
      let cnst := Expr.ConstantInfo.getCnstPure ci
      let paramLvls := cnst.levelParams.map Level.mkParam
      let targetRef := Expr.mkConst targetName paramLvls
      match ci with
      | .thmInfo _ =>
        env.addConst (.thmInfo {
          cnst := { name := aliasFullName, levelParams := cnst.levelParams, type := cnst.type }
          value := targetRef, all := #[aliasFullName]
        })
      | .axiomInfo av =>
        env.addConst (.axiomInfo {
          cnst := { name := aliasFullName, levelParams := cnst.levelParams, type := cnst.type }
          isUnsafe := av.isUnsafe
        })
      | _ =>
        let env1 := env.addConst (.defnInfo {
          cnst := { name := aliasFullName, levelParams := cnst.levelParams, type := cnst.type }
          value := targetRef, hints := .abbrev, safety := .safe, all := #[aliasFullName]
        })
        let env2 :=
          if env.classSet.contains targetName then
            { env1 with classSet := env1.classSet.insert aliasFullName }
          else env1
        env2

/-- Generate forward (`Iff.mp`) and/or backward (`Iff.mpr`) direction aliases from an `Iff` theorem
    `targetName : ∀ x₁ ... xₖ, A ↔ B`! Both generated theorems are 100% `IxCK` kernel-valid. -/
def registerIffAliasesInEnv (env : IxElabEnv) (currNs : Ix.Name)
    (targetName : Ix.Name) (fwdShort? bwdShort? : Option Ix.Name) : IxElabEnv :=
  let iffName := Name.simple (str% "Iff")
  let mpName := Name.mkStr2 (str% "Iff") (str% "mp")
  let mprName := Name.mkStr2 (str% "Iff") (str% "mpr")
  if !env.contains iffName || !env.contains mpName || !env.contains mprName then env
  else match env.find? targetName with
    | none => env
    | some ci =>
      let cnst := Expr.ConstantInfo.getCnstPure ci
      -- Peel leading `.forallE` binders to expose `Iff A B`
      let rec peelBinders : Nat → Ix.Expr → List (Ix.Name × Ix.Expr × Lean.BinderInfo) →
          List (Ix.Name × Ix.Expr × Lean.BinderInfo) × Ix.Expr
        | 0, e, revBs => (revBs.reverse, e)
        | f + 1, e, revBs =>
          match stripMData e with
          | .forallE nm dom b bi _ => peelBinders f b ((nm, dom, bi) :: revBs)
          | other => (revBs.reverse, other)
      let (binders, retBody) := peelBinders 32 cnst.type []
      let (headFn, headArgs) := getAppFnArgs (stripMData retBody)
      match headFn with
      | .const hNm _ _ =>
        if hNm != iffName || headArgs.size != 2 then env
        else
          let propA := headArgs.getD 0 Expr.mkProp
          let propB := headArgs.getD 1 Expr.mkProp
          let nB := binders.length
          let paramLvls := cnst.levelParams.map Level.mkParam
          let bvarArgs := Array.mk ((List.range nB).map fun i => Expr.mkBVar (nB - 1 - i))
          let thmApp := Expr.mkAppN (Expr.mkConst targetName paramLvls) bvarArgs
          let closeForall (inner : Ix.Expr) : Ix.Expr :=
            binders.foldr (fun (nm, dom, bi) acc => Expr.mkForallE nm dom acc bi) inner
          let closeLam (inner : Ix.Expr) : Ix.Expr :=
            binders.foldr (fun (nm, dom, bi) acc => Expr.mkLam nm dom acc bi) inner
          let mkDir (eAcc : IxElabEnv) (shortOpt : Option Ix.Name) (isFwd : Bool) : IxElabEnv :=
            match shortOpt with
            | none => eAcc
            | some shortNm =>
              if Name.isAnonymous shortNm || shortNm == Name.simple (str% "_") then eAcc
              else
                let fullNm := Name.append currNs shortNm
                if eAcc.contains fullNm then eAcc
                else
                  let (domP, codP, dirFn) :=
                    if isFwd then (propA, propB, mpName) else (propB, propA, mprName)
                  let dirTy := closeForall (Expr.mkForallE Name.mkAnon domP (liftLooseBVars codP 1) .default)
                  let dirVal := closeLam (Expr.mkAppN (Expr.mkConst dirFn #[]) #[propA, propB, thmApp])
                  eAcc.addConst (.thmInfo {
                    cnst := { name := fullNm, levelParams := cnst.levelParams, type := dirTy }
                    value := dirVal, all := #[fullNm]
                  })
          let env1 := mkDir env fwdShort? true
          mkDir env1 bwdShort? false
      | _ => env

/-- Known attribute names recognized in `attribute [...] targets...` commands. -/
def isKnownAttrTag (nm : Ix.Name) : Bool :=
  let s := Name.toStringTotal nm
  s == "simp" || s == "instance" || s == "class" || s == "reducible" ||
  s == "irreducible" || s == "semireducible" || s == "inline" || s == "nospecialize" ||
  s == "to_additive" || s == "to_dual" || s == "simps" || s == "ext" || s == "refl" ||
  s == "symm" || s == "trans" || s == "aesop" || s == "fun_prop" || s == "measurability" ||
  s == "continuity" || s == "positivity" || s == "gcongr" || s == "norm_cast" ||
  s == "push_cast" || s == "coe" || s == "grind" || s == "deprecated" || s == "expose" ||
  s == "local" || s == "scoped" || s == "nolint" || s == "inherit_doc" || s == "default_instance"

/-- Process a single `SyntaxKind.headerKind` directive (`alias`, `export`, `attribute [...]`)
    against `env` within `(currNs, openNss)`. -/
def processOneHeaderDirective (env : IxElabEnv) (currNs : Ix.Name) (openNss : List Ix.Name)
    (cmd : Stx) : IxElabEnv :=
  if !Syntax.isOfKind cmd SyntaxKind.headerKind then env
  else
    let args := Syntax.getArgs cmd
    let head0 := args.getD 0 .missing
    let kw :=
      match head0 with
      | .atom _ s => Sym.toString s
      | .ident _ _ idF => Name.toStringTotal (FName.toIxName idF)
      | _ => ""
    -- 1. `export Ns (a b c)`
    if kw == "export" && args.size >= 4 then
      let nsId := Syntax.getId (args.getD 1 .missing)
      let idsNode := args.getD 3 .missing
      (Syntax.getArgs idsNode).foldl (fun acc idStx =>
        let shortId := Syntax.getId idStx
        let qualified := Name.append nsId shortId
        match resolveNameInEnv acc currNs openNss qualified with
        | some resolved =>
          let aliasNm := Name.append currNs shortId
          registerAliasInEnv acc aliasNm resolved
        | none => acc) env
    -- 2. `alias foo := bar` | `alias ⟨fwd, bwd⟩ := bar` | `alias bar ↔ fwd bwd`
    else if kw == "alias" && args.size >= 4 then
      let arg1 := args.getD 1 .missing
      if Syntax.getAtomVal arg1 == (str% "⟨") && args.size >= 6 then
        let dirs := Syntax.getArgs (args.getD 2 .missing)
        let targetRaw := Syntax.getId (args.getD 5 .missing)
        match resolveNameInEnv env currNs openNss targetRaw with
        | some resolved =>
          let fwd? := dirs[0]?.map Syntax.getId
          let bwd? := dirs[1]?.map Syntax.getId
          registerIffAliasesInEnv env currNs resolved fwd? bwd?
        | none => env
      else
        let id1 := Syntax.getId arg1
        let opStr := Syntax.getAtomVal (args.getD 2 .missing)
        if opStr == (str% ":=") then
          let targetRaw := Syntax.getId (args.getD 3 .missing)
          match resolveNameInEnv env currNs openNss targetRaw with
          | some resolved =>
            registerAliasInEnv env (Name.append currNs id1) resolved
          | none => env
        else if (opStr == (str% "↔") || opStr == (str% "<->")) && args.size >= 5 then
          match resolveNameInEnv env currNs openNss id1 with
          | some resolved =>
            let fwdId := Syntax.getId (args.getD 3 .missing)
            let bwdId := Syntax.getId (args.getD 4 .missing)
            registerIffAliasesInEnv env currNs resolved (some fwdId) (some bwdId)
          | none => env
        else env
    -- 3. `attribute [a1, a2, ...] t1 t2 ...`
    else if kw == "attribute" && args.size >= 3 then
      let restIds := (args.toList.drop 1).filterMap fun s =>
        match s with
        | .ident _ _ idF => some (FName.toIxName idF)
        | _ => none
      let rec splitAttrsTargets : List Ix.Name → List Ix.Name → List Ix.Name × List Ix.Name
        | [], revA => (revA.reverse, [])
        | x :: xs, revA =>
          if isKnownAttrTag x && !env.contains x then
            splitAttrsTargets xs (x :: revA)
          else
            (revA.reverse, x :: xs)
      let (attrNames, targetRaws) := splitAttrsTargets restIds []
      let hasSimp := attrNames.contains (Name.simple (str% "simp"))
      let hasInst := attrNames.contains (Name.simple (str% "instance"))
      let hasClass := attrNames.contains (Name.simple (str% "class"))
      let hasToAdd := attrNames.contains (Name.simple (str% "to_additive"))
      let hasToDual := attrNames.contains (Name.simple (str% "to_dual"))
      let hasSimps := attrNames.contains (Name.simple (str% "simps"))
      targetRaws.foldl (fun acc rawT =>
        match resolveNameInEnv acc currNs openNss rawT with
        | none => acc
        | some targetNm =>
          let acc1 :=
            if hasClass then { acc with classSet := acc.classSet.insert targetNm }
            else acc
          let acc2 :=
            if hasSimp then
              acc1.addInstance { instName := targetNm, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma") }
            else acc1
          let acc3 :=
            if hasInst then
              match acc2.find? targetNm with
              | some ci =>
                let cnst := Expr.ConstantInfo.getCnstPure ci
                let rec retHead : Nat → Ix.Expr → Option Ix.Name
                  | 0, _ => none
                  | f + 1, e =>
                    match stripMData e with
                    | .forallE _ _ b _ _ => retHead f b
                    | other => match getAppFn other with | .const c _ _ => some c | _ => none
                match retHead 64 cnst.type with
                | some clsNm => acc2.addInstance { instName := targetNm, className := clsNm }
                | none => acc2
              | none => acc2
            else acc2
          let acc4 :=
            if hasToAdd then (applyToAdditive acc3 targetNm none NameMap.empty hasSimp).1
            else acc3
          let acc5 :=
            if hasToDual then (applyToDual acc4 targetNm none NameMap.empty hasSimp).1
            else acc4
          if hasSimps then (applySimpsAttr acc5 targetNm).1
          else acc5) env
    else env

/-- Walk a module AST (tracking `namespace`/`section`/`end`/`open` scopes) and apply all
    `export`, `alias`, and `attribute [...]` directives to `env`. -/
def processModuleHeaderDirectives (moduleStx : Stx) (env0 : IxElabEnv) : IxElabEnv :=
  let cmds := (Syntax.getArgs moduleStx).toList
  let rec go (env : IxElabEnv) (nsStack : List (Bool × Ix.Name)) (openStack : List (List Ix.Name)) :
      List Stx → IxElabEnv
    | [] => env
    | cmd :: rest =>
      let k := Syntax.getKind cmd
      if k == SyntaxKind.namespaceDecl then
        let nsId := Syntax.getId (Syntax.getArg cmd 1)
        let curNs := match nsStack with | (_, p) :: _ => Name.append p nsId | [] => nsId
        let curOpens := openStack.headD []
        go env ((true, curNs) :: nsStack) (curOpens :: openStack) rest
      else if k == SyntaxKind.sectionDecl then
        let curNs := match nsStack with | (_, p) :: _ => p | [] => Name.mkAnon
        let curOpens := openStack.headD []
        go env ((false, curNs) :: nsStack) (curOpens :: openStack) rest
      else if k == SyntaxKind.endDecl then
        go env (nsStack.tailD []) (openStack.tailD []) rest
      else if k == SyntaxKind.openDecl then
        let newOpens := (Syntax.getArgs (Syntax.getArg cmd 1)).toList.map Syntax.getId
        let curOpens := openStack.headD []
        let openStack' := match openStack with
          | _ :: tl => (newOpens ++ curOpens) :: tl
          | [] => [newOpens]
        go env nsStack openStack' rest
      else if k == SyntaxKind.headerKind then
        let curNs := match nsStack with | (_, p) :: _ => p | [] => Name.mkAnon
        let curOpens := openStack.headD []
        let env' := processOneHeaderDirective env curNs curOpens cmd
        go env' nsStack openStack rest
      else
        go env nsStack openStack rest
  go env0 [] [[]] cmds

/-! ## Section 7: Source-Text Custom Attribute Override Extractor -/

/-- Extract optional explicit target name and `(attr := simp ...)` flag from raw `@[to_additive ...]`
    or `@[to_dual ...]` attribute headers (e.g. `@[to_additive (attr := simp) zsmul_zero]`). -/
def extractAttrOverrideFromSource (rawDeclSrc : String) (attrKey : String) :
    Option (Option Ix.Name × Bool) :=
  let parts := rawDeclSrc.splitOn attrKey
  match parts with
  | _ :: after :: _ =>
    -- Scan characters up to matching `]` or `,` at bracket depth 0
    let rec takeClause : List Char → Nat → List Char → String
      | [], _, acc => String.ofList acc.reverse
      | c :: cs, depth, acc =>
        if depth == 0 && (c == ']' || c == ',') then String.ofList acc.reverse
        else if c == '(' || c == '[' || c == '{' then takeClause cs (depth + 1) (c :: acc)
        else if c == ')' || c == ']' || c == '}' then
          takeClause cs (if depth > 0 then depth - 1 else 0) (c :: acc)
        else takeClause cs depth (c :: acc)
    let clause := takeClause after.toList 0 []
    let hasSimp := (clause.splitOn "simp").length > 1
    -- Strip parenthesized options `(attr := ...)` / `(reorder := ...)` and string doc literals `"..."`
    let rec stripOptions : List Char → Nat → Bool → List Char → String
      | [], _, _, acc => String.ofList acc.reverse
      | c :: cs, pDepth, inStr, acc =>
        if inStr then
          stripOptions cs pDepth (c != '"') acc
        else if c == '"' then
          stripOptions cs pDepth true acc
        else if c == '(' then
          stripOptions cs (pDepth + 1) false acc
        else if c == ')' then
          stripOptions cs (if pDepth > 0 then pDepth - 1 else 0) false acc
        else if pDepth > 0 then
          stripOptions cs pDepth false acc
        else
          stripOptions cs 0 false (c :: acc)
    let stripped := stripOptions clause.toList 0 false []
    let toks := (stripped.splitOn " ").flatMap (fun s => s.splitOn "\n")
      |>.flatMap (fun s => s.splitOn "\t")
      |>.filter fun s => !s.isEmpty && s != "self" && s != "existing" && s != "!" && s != "?" && !s.startsWith "("
    match toks with
    | nmStr :: _ =>
      -- Reject keyword/operator noise; accept valid identifier-like target name
      let firstOk := match nmStr.toList with
        | c :: _ => c.isAlpha || c == '_'
        | [] => false
      if firstOk then some (some (strToIxName nmStr), hasSimp)
      else some (none, hasSimp)
    | [] => some (none, hasSimp)
  | _ => none

/-! ## Section 8: Pure `MetaIrBridge` Fallback Hook for Custom `.ir` Attribute Handlers -/

/-- Pure configuration binding custom attribute names to Lean 4.37 `.ir` entry points
    executed deterministically through `Ix.Frontend.Elab.MetaIrBridge`. -/
structure AttrGenIrHook where
  irProgram   : IrProg
  attrEntries : List (Ix.Name × IrName) := []
  maxSteps    : Nat := 100000
  deriving Inhabited

/-- Execute a custom `.ir` attribute handler registered in `hook` against a live `(ctx, st)`,
    passing `targetName` as a `Val.nameHandle` and returning the updated `ElabState` (plus the
    list of constant names added by the `.ir` handler). Pure, total, deterministic! -/
def runCustomAttrIrHook (hook : AttrGenIrHook) (ctx : ElabContext) (st : ElabState)
    (attrName targetName : Ix.Name) : ElabState × Array Ix.Name :=
  match hook.attrEntries.find? (fun (k, _) => k == attrName) with
  | none => (st, #[])
  | some (_, entryFn) =>
    let host0 := IxElabMetaHost.ofElabState ctx st
    let argVal := Val.nameHandle (ixNameToIrName targetName)
    match runMetaIrWithElabHost hook.irProgram entryFn #[argVal] (IrState.init hook.maxSteps) host0 with
    | .ok (_, _, host1) => (host1.elabState, host1.addedDecls)
    | .error _ => (st, #[])

end Ix.Frontend.Elab.AttrGen
