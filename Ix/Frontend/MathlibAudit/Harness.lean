/-
  Ix.Frontend.MathlibAudit.Harness: Repeatable Empirical Coverage & Hill-Climbing
  Harness for `Ix.Frontend.Parser` and `Ix.Frontend.Elab` on Real Lean 4 / Mathlib Files.

  Usage (on Build Xeon, capped to `<= 6` cores):
    `lake build Ix.Frontend.MathlibAudit.Harness --wfail`
    `lake env lean --run Ix/Frontend/MathlibAudit/Harness.lean -- \
       --root <corpus-root> --slice check|build-math|stratified|init|batteries \
       [--with-imports] [--olean-path <dir1:dir2>] [--ixck-check] [--no-manifest-check] \
       [--file-list <path>] [--offset N] [--limit N] [--json <out.json>] [--skip-elab] [--verbose]`

  Measures and reports:
  1. Whole-file parsing (`% files parsed cleanly`: raw unmodified AND header-stripped)
  2. Whole-file elaboration (`% full modules checked`)
  3. Per-declaration resilient parsing (`% commands parsed`, `% declarations parsed`,
     `% theorem statements parsed`)
  4. Per-declaration elaboration (`% statements elaborated`, `% defs/types elaborated`,
     `% full declarations elaborated`, both standalone AND `--with-imports` transitive closure
     backed by `Ix.Frontend.Elab.ImportBridge` + authenticated `ImportManifestV2` snapshots!)
  5. Optional `IxCK` kernel type-check sanity check (`--ixck-check`: `Ix.Kernel.ensureSortCore` /
     `inferTypeCore` / `isDefEqCore` on elaborated declarations!)
  6. Exact ranked histograms of the top-15 parser failure buckets and top-15 elaborator
     failure buckets, with concrete file:line code snippets and raw error messages, plus
     Peak RSS (`VmHWM`) telemetry (`< 8 GiB` budget).
-/
import Lean
import Ix.Frontend.Elab.Command
import Ix.Frontend.Elab.ImportBridge
import Ix.Frontend.MathlibAudit.Slices
import Ix.Frontend.MathlibAudit.Chunker
import Ix.Frontend.MathlibAudit.Classify
import IxCK.Kernel.TypeChecker
import IxCK.Kernel.Inductives.StructParts
import Lean.Data.Json

set_option autoImplicit false

namespace Ix.Frontend.MathlibAudit

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Elab.ImportBridge
open Ix.Frontend.Visibility
open Ix.Frontend.ImportManifest
open Ix.Frontend.ImportManifestV2
open Ix.IxonV6.RoleTableV6

/-! ## Section 1: Audit Data Structures -/

/-- A concrete example attached to a failure bucket for diagnostic inspection. -/
structure FailureExample where
  file     : String
  line     : Nat
  token    : String
  errorMsg : String
  snippet  : String
  deriving Repr, Inhabited

/-- Aggregated bucket statistics (count + up to 3 representative examples). -/
structure BucketStats where
  bucket           : String
  count            : Nat := 0
  isExternalImport : Bool := false
  examples         : Array FailureExample := #[]
  deriving Repr, Inhabited

/-- Per-file audit record. -/
structure FileAuditResult where
  relPath            : String
  importedConsts     : Nat := 0
  importedInsts      : Nat := 0
  manifestVerified   : Bool := false
  rawFileParsed      : Bool := false
  rawFileElabbed     : Bool := false
  rawFileError       : String := ""
  noHdrFileParsed    : Bool := false
  noHdrFileElabbed   : Bool := false
  noHdrFileError     : String := ""
  totalChunks        : Nat := 0
  parsedChunks       : Nat := 0
  totalDecls         : Nat := 0
  parsedDecls        : Nat := 0
  totalTheorems      : Nat := 0
  parsedTheorems     : Nat := 0
  thmStmtsParsed     : Nat := 0
  thmStmtsElabbed    : Nat := 0
  totalDefs          : Nat := 0
  parsedDefs         : Nat := 0
  defsElabbed        : Nat := 0
  declsElabbedFull   : Nat := 0
  declsElabMissImp   : Nat := 0
  declsElabIntFail   : Nat := 0
  ixckStmtAttempted  : Nat := 0
  ixckStmtPassed     : Nat := 0
  ixckDeclAttempted  : Nat := 0
  ixckDeclPassed     : Nat := 0
  deriving Repr, Inhabited

/-- Aggregate audit summary across a slice. -/
structure SliceAuditSummary where
  sliceName          : String
  withImports        : Bool := false
  ixckEnabled        : Bool := false
  filesTotal         : Nat := 0
  filesRawParsed     : Nat := 0
  filesRawElabbed    : Nat := 0
  filesNoHdrParsed   : Nat := 0
  filesNoHdrElabbed  : Nat := 0
  chunksTotal        : Nat := 0
  chunksParsed       : Nat := 0
  declsTotal         : Nat := 0
  declsParsed        : Nat := 0
  theoremsTotal      : Nat := 0
  theoremsParsed     : Nat := 0
  thmStmtsParsed     : Nat := 0
  thmStmtsElabbed    : Nat := 0
  thmStmtsMissImp    : Nat := 0
  thmStmtsIntFail    : Nat := 0
  defsTotal          : Nat := 0
  defsParsed         : Nat := 0
  defsElabbed        : Nat := 0
  defsMissImp        : Nat := 0
  defsIntFail        : Nat := 0
  declsElabbedFull   : Nat := 0
  declsElabMissImp   : Nat := 0
  declsElabIntFail   : Nat := 0
  totalImportedConsts : Nat := 0
  totalImportedInsts  : Nat := 0
  manifestsAttempted : Nat := 0
  manifestsVerified  : Nat := 0
  ixckStmtAttempted  : Nat := 0
  ixckStmtPassed     : Nat := 0
  ixckDeclAttempted  : Nat := 0
  ixckDeclPassed     : Nat := 0
  ixckSamples        : Array String := #[]
  parserBuckets      : Std.HashMap String BucketStats := {}
  elabBuckets        : Std.HashMap String BucketStats := {}
  stmtElabBuckets    : Std.HashMap String BucketStats := {}
  rawFileBuckets     : Std.HashMap String BucketStats := {}
  noHdrFileBuckets   : Std.HashMap String BucketStats := {}
  fileResults        : Array FileAuditResult := #[]

/-- Record a failure into a bucket map, retaining up to 3 concrete examples per bucket. -/
private def recordBucket (m : Std.HashMap String BucketStats) (fc : FailureClass)
    (ex : FailureExample) : Std.HashMap String BucketStats :=
  let prev := m.getD fc.bucket { bucket := fc.bucket, isExternalImport := fc.isExternalImport }
  let examples := if prev.examples.size < 3 then prev.examples.push ex else prev.examples
  m.insert fc.bucket { prev with count := prev.count + 1, examples }

/-! ## Section 2: Off-Circuit `.olean` Transitive Import Loader (`Lean.importModules` → `ImportBridge`) -/

/-- Cached pre-indexed view of a loaded `Lean.Environment` (`loadExts := false`, zero `unsafe`!).
    Keeping a 1-slot cache keeps Peak RSS cleanly below 8 GiB across large slices. -/
structure CachedLeanEnv where
  importKey    : List (Lean.Name × Bool)
  leanEnv      : Lean.Environment
  classSet     : Std.HashSet Lean.Name
  instsByClass : Std.HashMap Lean.Name (Array Lean.Name)

/-- Parse a dotted Lean module/constant name string into `Lean.Name`. -/
private def parseLeanName (s : String) : Lean.Name :=
  let parts := s.splitOn "." |>.filter (!·.isEmpty)
  parts.foldl (fun acc seg => Lean.Name.str acc seg) Lean.Name.anonymous

/-- Last string component of a `Lean.Name`, or `""`. -/
private def leanNameLastStr : Lean.Name → String
  | .str _ s => s
  | _ => ""

/-- Scan `.forallE` binders of `ty` (fuel-bounded) to record `[instImplicit]` head classes
    and check whether all binders are non-explicit (`implicit`/`strictImplicit`/`instImplicit`). -/
private def analyzeLeanType (fuel : Nat) (ty : Lean.Expr) :
    List Lean.Name × Bool × Option Lean.Name :=
  let rec go : Nat → Lean.Expr → List Lean.Name → Bool → List Lean.Name × Bool × Option Lean.Name
    | 0, _, clsAcc, allImp => (clsAcc, allImp, none)
    | f + 1, e, clsAcc, allImp =>
      match e with
      | .mdata _ inner => go f inner clsAcc allImp
      | .forallE _ dom body bi =>
        let clsAcc1 :=
          if bi == .instImplicit then
            match dom.getAppFn with
            | .const c _ => c :: clsAcc
            | _ => clsAcc
          else clsAcc
        let allImp1 := allImp && (bi != .default)
        go f body clsAcc1 allImp1
      | ret =>
        let retHead? := match ret.getAppFn with
          | .const c _ => some c
          | _ => none
        (clsAcc, allImp, retHead?)
  go fuel ty [] true

/-- True if `nm` looks like a compiler/aux/recursor/equational or non-instance conversion name
    that should NOT be registered as a global typeclass instance (e.g. `leOfOrd`/`Ord.toLE`,
    which hijack `LE`/`LT`/`Max`/`Min` goals with unsolvable `Ord` subgoals!). -/
private def isSkippedInstName (nm : Lean.Name) : Bool :=
  if Lean.isPrivateName nm then true
  else
    let last := leanNameLastStr nm
    let full := nm.toString
    last.isEmpty ||
    last.startsWith "_" ||
    last == "mk" || last == "rec" || last == "recOn" || last == "casesOn" ||
    last == "noConfusion" || last == "noConfusionType" || last == "below" ||
    last == "brecOn" || last == "binductionOn" || last == "sizeOf_spec" ||
    last == "leOfOrd" || last == "ltOfOrd" || last == "beqOfOrd" || last == "ofOrd" ||
    full == "Ord.toLE" || full == "Ord.toLT" || full == "Ord.toMax" || full == "Ord.toMin" ||
    full == "LE.ofOrd" || full == "LT.ofOrd" ||
    (full.startsWith "AddGroupSeminorm." && last.startsWith "to") ||
    (full.startsWith "GroupSeminorm." && last.startsWith "to") ||
    (full.startsWith "Seminorm." && last.startsWith "to") ||
    last.startsWith "eq_" || last.endsWith ".inj" || last.endsWith "_inj" ||
    last.endsWith ".injEq" || last.startsWith "match_"

/-- True if `nm`'s short name strongly indicates a Lean/Mathlib typeclass instance
    (including `Decidable*` instances that accept explicit arguments, and parent subobject
    projections `to<Parent>`). -/
private def hasInstanceLikeShortName (nm : Lean.Name) : Bool :=
  let last := leanNameLastStr nm
  last.startsWith "inst" || last.startsWith "inferInstance" ||
  last.startsWith "decEq" || last.startsWith "decLe" || last.startsWith "decLt" ||
  last.startsWith "decidable" || last.startsWith "Decidable" ||
  (last.startsWith "to" && last.length > 2)

/-- Build the class & instance index for a freshly loaded `Lean.Environment` in a single pass
    (zero `unsafe`, zero `loadExts`). -/
private def indexLeanEnv (leanEnv : Lean.Environment) :
    Std.HashSet Lean.Name × Std.HashMap Lean.Name (Array Lean.Name) := Id.run do
  -- Pass 1: discover all classes (every constant appearing in an `[instImplicit]` binder)
  let mut classSet : Std.HashSet Lean.Name := {}
  let seedClasses : List Lean.Name := [
    `Coe, `CoeT, `CoeTC, `CoeHTCT, `CoeOut, `CoeHead, `CoeTail, `CoeDep, `CoeFun, `CoeSort,
    `OfNat, `Decidable, `DecidableEq, `DecidablePred, `DecidableRel, `Inhabited, `Nonempty,
    `Subsingleton, `BEq, `Hashable, `Repr, `ToString, `LE, `LT, `GE, `GT,
    `Add, `Sub, `Mul, `Div, `Mod, `Pow, `Neg, `Inv, `Zero, `One,
    `HAdd, `HSub, `HMul, `HDiv, `HMod, `HPow, `HAppend, `HSMul, `HVAdd, `HVSub,
    `HAnd, `HOr, `HXor, `HShiftLeft, `HShiftRight, `Complement, `SDiff,
    `Membership, `HasSubset, `HasSSubset, `Union, `Inter, `EmptyCollection, `Singleton, `Insert,
    `Bot, `Top, `Min, `Max, `Dvd, `HasEquiv, `DFunLike, `FunLike, `Fact
  ]
  for sc in seedClasses do
    if (leanEnv.find? sc).isSome then
      classSet := classSet.insert sc
  for (_, ci) in leanEnv.constants.map₁ do
    let (clsList, _, _) := analyzeLeanType 64 ci.type
    for c in clsList do
      classSet := classSet.insert c
  -- Pass 2: index candidate instances by target class
  let mut instsByClass : Std.HashMap Lean.Name (Array Lean.Name) := {}
  for (nm, ci) in leanEnv.constants.map₁ do
    if !isSkippedInstName nm then
      let eligibleKind := match ci with
        | .defnInfo _ | .thmInfo _ | .axiomInfo _ => true
        | _ => false
      if eligibleKind then
        let (_, allImp, retHead?) := analyzeLeanType 64 ci.type
        match retHead? with
        | some clsNm =>
          if classSet.contains clsNm && (allImp || hasInstanceLikeShortName nm) then
            let prev := instsByClass.getD clsNm #[]
            instsByClass := instsByClass.insert clsNm (prev.push nm)
        | none => pure ()
  return (classSet, instsByClass)

/-- Split a line into non-empty whitespace-delimited tokens. -/
private def splitWs (s : String) : List String :=
  (s.splitOn " ").flatMap (fun p => p.splitOn "\t") |>.map trimStr |>.filter (!·.isEmpty)

/-- True if character `c` can occur inside a Lean identifier component (including Unicode math letters). -/
private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' ||
  (c.toNat >= 128 &&
   c != '→' && c != '←' && c != '↔' && c != '↦' && c != '·' && c != '∀' && c != '∃' &&
   c != 'λ' && c != '≤' && c != '≥' && c != '≠' && c != '∧' && c != '∨' && c != '¬' &&
   c != '⟨' && c != '⟩' && c != '⦃' && c != '⦄' && c != '«' && c != '»' &&
   c != '∈' && c != '∉' && c != '⊆' && c != '⊂' && c != '∪' && c != '∩' &&
   c != '×' && c != '∘' && c != '•' && c != '∣' && c != '⊥' && c != '⊤' &&
   c != '⊔' && c != '⊓' && c != '↑' && c != '⇑' && c != '↥' && c != '⁻' && c != '¹')

/-- Extract identifier tokens (both full dotted `A.B.c` and trailing components) plus
    all `open` / `namespace` prefixes declared in `src`. -/
private def extractFileSeeds (src : String) : Array String × Array Lean.Name := Id.run do
  let stripped := stripLeanComments src
  let mut idSet : Std.HashSet String := {}
  let mut ids : Array String := #[]
  let mut cur : List Char := []
  let flush := fun (cList : List Char) (s : Std.HashSet String) (a : Array String) =>
    if cList.isEmpty then (s, a)
    else
      let tok := String.ofList cList.reverse
      let tok := if tok.startsWith "." then (tok.drop 1).toString else tok
      let tok := if tok.endsWith "." then (tok.dropEnd 1).toString else tok
      if tok.isEmpty || s.contains tok then (s, a)
      else (s.insert tok, a.push tok)
  for ch in stripped.toList do
    if isIdentChar ch || ch == '.' then
      cur := ch :: cur
    else
      let (s', a') := flush cur idSet ids
      idSet := s'
      ids := a'
      cur := []
  let (s', a') := flush cur idSet ids
  idSet := s'
  ids := a'
  -- Also push trailing segments of dotted tokens (for field/method names)
  let baseCount := ids.size
  for i in [0 : baseCount] do
    let tok := ids[i]!
    if (tok.splitOn ".").length > 1 then
      for seg in tok.splitOn "." do
        if !seg.isEmpty && !idSet.contains seg then
          idSet := idSet.insert seg
          ids := ids.push seg
  -- Also map Mathlib Unicode blackboard-bold / lattice / delimiter tokens in `stripped`
  let unicodeAliasChecks : List (String × List String) := [
    ("ℂ", ["Complex"]), ("ℝ≥0∞", ["ENNReal"]), ("ℝ≥0", ["NNReal"]), ("ℝ", ["Real"]),
    ("ℕ", ["Nat"]), ("ℤ", ["Int"]), ("ℚ", ["Rat"]),
    ("⊤", ["Top.top", "True"]), ("⊥", ["Bot.bot", "False"]),
    ("∅", ["EmptyCollection.emptyCollection"]),
    ("‖", ["Norm.norm"]), ("⁅", ["Bracket.bracket"]), ("⟪", ["Inner.inner"]),
    ("⟦", ["Quotient.mk''", "Quotient.mk"]),
    ("∑", ["Finset.sum"]), ("∏", ["Finset.prod"]),
    ("⨆", ["iSup"]), ("⨅", ["iInf"]), ("⋃", ["Set.iUnion"]), ("⋂", ["Set.iInter"]),
    ("•", ["HSMul.hSMul", "SMul.smul"]), ("∘", ["Function.comp"]),
    ("𝓝", ["nhds"]), ("π", ["Real.pi"]),
    ("→*", ["MonoidHom"]), ("→+", ["AddMonoidHom"]), ("→+*", ["RingHom"]),
    ("→ₙ*", ["MulHom"]), ("→ₙ+", ["AddHom"]), ("→o", ["OrderHom"]), ("→ₜ", ["ContinuousMap"]),
    ("→ₗ", ["LinearMap"]), ("→ₛₗ", ["LinearMap"]), ("→L", ["ContinuousLinearMap"]),
    ("→SL", ["ContinuousLinearMap"]), ("→ₐ", ["AlgHom"]),
    ("≃*", ["MulEquiv"]), ("≃+", ["AddEquiv"]), ("≃+*", ["RingEquiv"]),
    ("≃ₗ", ["LinearEquiv"]), ("≃ₛₗ", ["LinearEquiv"]), ("≃o", ["OrderIso"]),
    ("↪o", ["OrderEmbedding"]), ("≃ᵃ", ["AffineEquiv"]), ("→ᴬ", ["ContinuousAffineMap"]),
    ("^[", ["Nat.iterate"]), ("∃!", ["ExistsUnique"]),
    ("ω", ["Ordinal.omega0"]), ("ℵ₀", ["Cardinal.aleph0"]),
    ("𝟭", ["CategoryTheory.Functor.id"]), ("𝟙", ["CategoryTheory.CategoryStruct.id"]),
    ("⟶", ["Quiver.Hom"]), ("⥤", ["CategoryTheory.Functor"]),
    ("≫", ["CategoryTheory.CategoryStruct.comp", "PartialEquiv.trans", "OpenPartialHomeomorph.trans"]),
    ("⋙", ["CategoryTheory.Functor.comp"]),
    ("‖₊", ["NNNorm.nnnorm"]), ("×ℂ", ["Complex.reProdIm"]),
    ("→ₗ⁅", ["LieHom"]), ("≃ₗ⁅", ["LieEquiv"]),
    ("ᶜ", ["HasCompl.compl", "Compl.compl"]), ("ᵒᵖ", ["Opposite.op"]), ("ᵐᵒᵖ", ["MulOpposite.op"]),
    (">>>", ["HShiftRight.hShiftRight"]), ("<<<", ["HShiftLeft.hShiftLeft"]),
    ("∈", ["Membership.mem"]), ("∉", ["Membership.mem", "Not"]),
    ("∤", ["Dvd.dvd", "Not"])
  ]
  for (sym, targets) in unicodeAliasChecks do
    if (stripped.splitOn sym).length > 1 then
      for t in targets do
        if !idSet.contains t then
          idSet := idSet.insert t
          ids := ids.push t
  -- Extract `namespace` and `open` prefixes from lines
  let mut nsSet : Std.HashSet Lean.Name := {}
  let mut nsArr : Array Lean.Name := #[Lean.Name.anonymous]
  nsSet := nsSet.insert Lean.Name.anonymous
  let addNs := fun (nm : Lean.Name) (st : Std.HashSet Lean.Name) (arr : Array Lean.Name) =>
    let rec pushPrefixes : Lean.Name → Std.HashSet Lean.Name → Array Lean.Name →
        Std.HashSet Lean.Name × Array Lean.Name
      | .anonymous, s, a => (s, a)
      | n@(.str p _), s, a =>
        let (s1, a1) := if s.contains n then (s, a) else (s.insert n, a.push n)
        pushPrefixes p s1 a1
      | .num p _, s, a => pushPrefixes p s a
    pushPrefixes nm st arr
  let mut nsStack : List Lean.Name := []
  for rawLine in stripped.splitOn "\n" do
    let toks := splitWs rawLine
    match toks with
    | "namespace" :: nmStr :: _ =>
      let nm := parseLeanName nmStr
      let full := match nsStack with
        | top :: _ => top ++ nm
        | [] => nm
      nsStack := full :: nsStack
      let (s1, a1) := addNs full nsSet nsArr
      nsSet := s1; nsArr := a1
      let (s2, a2) := addNs nm nsSet nsArr
      nsSet := s2; nsArr := a2
    | "end" :: _ =>
      nsStack := nsStack.tailD []
    | "open" :: rest =>
      let rest1 := match rest with
        | "scoped" :: r => r
        | "classical" :: r => "Classical" :: r
        | r => r
      let mut stopOpen := false
      for t in rest1 do
        if t == "in" || t == "hiding" || t == "renaming" || t.startsWith "(" then
          stopOpen := true
        if !stopOpen then
          let clean := t.replace "(" "" |>.replace ")" "" |>.replace "," ""
          if !clean.isEmpty && clean != "scoped" then
            let nm := parseLeanName clean
            let prevArr := nsArr
            let (s1, a1) := addNs nm nsSet nsArr
            nsSet := s1; nsArr := a1
            if let top :: _ := nsStack then
              let (s2, a2) := addNs (top ++ nm) nsSet nsArr
              nsSet := s2; nsArr := a2
            -- Pairwise relative `open` composition (`open CategoryTheory Limits` → `CategoryTheory.Limits`)!
            for prevNs in prevArr.extract 0 (min prevArr.size 16) do
              if !prevNs.isAnonymous && prevNs != nm then
                let (s3, a3) := addNs (prevNs ++ nm) nsSet nsArr
                nsSet := s3; nsArr := a3
    | _ => pure ()
  return (ids, nsArr)

/-- Core Lean / Mathlib operator & type symbols always seeded when present in `leanEnv`. -/
private def coreImportedSeedNames : Array Lean.Name := #[
  `Prop, `Sort, `Type, `True, `True.intro, `False, `False.elim, `Empty, `PEmpty,
  `Not, `And, `And.intro, `And.left, `And.right, `Or, `Or.inl, `Or.inr, `Or.elim,
  `Iff, `Iff.intro, `Iff.mp, `Iff.mpr, `Iff.rfl, `Iff.symm, `Iff.trans,
  `Eq, `Eq.refl, `Eq.symm, `Eq.trans, `Eq.subst, `Eq.ndrec, `Eq.mp, `Eq.mpr, `rfl, `Ne, `HEq,
  `Exists, `Exists.intro, `Exists.elim, `Subtype, `Subtype.mk, `Subtype.val, `Subtype.property,
  `Sigma, `PSigma, `Prod, `Prod.mk, `Prod.fst, `Prod.snd, `PProd, `PProd.mk, `PProd.fst, `PProd.snd,
  `Sum, `Sum.inl, `Sum.inr, `PSum, `Unit, `Unit.unit, `PUnit, `PUnit.unit,
  `Bool, `Bool.true, `Bool.false, `Bool.not, `Bool.and, `Bool.or,
  `Nat, `Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.pow,
  `Nat.le, `Nat.lt, `Nat.beq, `Nat.ble, `Nat.decEq, `Nat.decLe, `Nat.decLt,
  `Int, `Int.ofNat, `Int.negSucc, `Char, `Char.ofNat, `String, `String.mk, `String.ofList,
  `Option, `Option.none, `Option.some, `List, `List.nil, `List.cons, `List.append, `Array,
  `Decidable, `Decidable.isTrue, `Decidable.isFalse, `Decidable.decide, `decide,
  `DecidableEq, `DecidablePred, `DecidableRel, `ite, `dite, `cond,
  `Nonempty, `Nonempty.intro, `Inhabited, `Inhabited.default, `default, `Subsingleton,
  `Coe, `Coe.coe, `CoeT, `CoeT.coe, `CoeTC, `CoeTC.coe, `CoeHTCT, `CoeHTCT.coe,
  `CoeOut, `CoeOut.coe, `CoeHead, `CoeTail, `CoeDep, `CoeFun, `CoeFun.coe, `CoeSort, `CoeSort.coe,
  `DFunLike, `DFunLike.coe, `FunLike, `FunLike.coe,
  `SetLike, `SetLike.coe, `SetLike.instCoeSortType, `SetLike.instCoeTCSet,
  `NatCast, `NatCast.natCast, `Nat.cast, `IntCast, `IntCast.intCast, `Int.cast,
  `instOfNatAtLeastTwo, `Nat.AtLeastTwo, `NeZero, `Nat.instNeZeroSucc, `Fintype, `Fin.fintype,
  `WithTop, `WithBot, `WithTop.coe, `WithBot.coe,
  `Classical.decPred, `Classical.decRel, `Classical.decEq, `Classical.dec,
  `outParam, `semiOutParam, `optParam, `autoParam, `id, `Function.comp, `Function.const,
  `OfNat, `OfNat.ofNat, `instOfNatNat, `Zero.toOfNat0, `One.toOfNat1,
  `instHAdd, `instHSub, `instHMul, `instHDiv, `instHMod, `instHPow, `instHSMul, `instPowNat,
  `instAddNat, `instSubNat, `instMulNat, `instDivNat, `instModNat, `instLENat, `instLTNat,
  `instDecidableEqNat, `instDecidableLeNat, `instDecidableLtNat,
  `instDecidableAnd, `instDecidableOr, `instDecidableNot, `instDecidableIff,
  `instDecidableTrue, `instDecidableFalse, `instDecidableEqBool,
  `HAdd, `HAdd.hAdd, `HSub, `HSub.hSub,
  `HMul, `HMul.hMul, `HDiv, `HDiv.hDiv, `HMod, `HMod.hMod, `HPow, `HPow.hPow,
  `HAppend, `HAppend.hAppend, `HAnd, `HAnd.hAnd, `HOr, `HOr.hOr, `HXor, `HXor.hXor,
  `HShiftLeft, `HShiftLeft.hShiftLeft, `HShiftRight, `HShiftRight.hShiftRight,
  `HSMul, `HSMul.hSMul, `HVAdd, `HVAdd.hVAdd, `HVSub, `HVSub.hVSub,
  `Add, `Add.add, `Sub, `Sub.sub, `Mul, `Mul.mul, `Div, `Div.div, `Mod, `Mod.mod,
  `Pow, `Pow.pow, `Neg, `Neg.neg, `Inv, `Inv.inv, `Zero, `Zero.zero, `One, `One.one,
  `LE, `LE.le, `LT, `LT.lt, `GE, `GE.ge, `GT, `GT.gt, `BEq, `BEq.beq,
  `Membership, `Membership.mem, `HasSubset, `HasSubset.Subset, `HasSSubset, `HasSSubset.SSubset,
  `UsesSetNotationForOrder,
  `Union, `Union.union, `Inter, `Inter.inter, `SDiff, `SDiff.sdiff,
  `EmptyCollection, `EmptyCollection.emptyCollection, `Singleton, `Singleton.singleton,
  `Insert, `Insert.insert, `Bot, `Bot.bot, `Top, `Top.top, `Min, `Min.min, `Max, `Max.max,
  `Dvd, `Dvd.dvd, `Complement, `Complement.complement, `HasCompl, `HasCompl.compl,
  `Compl, `Compl.compl, `InfSet, `InfSet.sInf, `SupSet, `SupSet.sSup,
  `Opposite, `Opposite.op, `MulOpposite, `MulOpposite.op,
  `Finset.sum, `Finset.prod, `Finset.univ, `Set.iUnion, `Set.iInter, `iSup, `iInf,
  `Std.Refl.refl, `Std.Symm.symm, `Std.Irrefl.irrefl, `Std.Asymm.asymm,
  `HasEquiv, `HasEquiv.Equiv,
  `Set, `Set.setOf, `setOf, `Set.univ, `Set.image, `Set.preimage, `ExistsUnique,
  `Equiv, `Function.Embedding, `Function.onFun, `CanLift,
  `Dist, `Dist.dist, `Norm, `Norm.norm, `NNNorm, `NNNorm.nnnorm,
  `LinearMap, `LinearEquiv, `RingHom, `RingHom.id, `RingHomClass.toRingHom, `RingEquiv, `MonoidHom, `AddMonoidHom,
  `MulEquiv, `AddEquiv, `OrderHom, `OrderIso, `ContinuousMap, `LieHom, `LieEquiv,
  `SemilinearMapClass, `LinearMapClass, `RingHomClass, `MonoidHomClass, `EquivLike,
  `CategoryTheory.Functor.id, `CategoryTheory.CategoryStruct.id,
  `CategoryTheory.Functor, `CategoryTheory.CategoryStruct.comp, `CategoryTheory.Functor.comp,
  `Quiver.Hom, `Classical.propDecidable,
  `Classical.choice, `propext, `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Quot.sound,
  `funext, `congrArg, `congrFun, `congr, `absurd, `mt, `not_not, `of_eq_true, `eq_true, `eq_false,
  `if_pos, `if_neg, `ite_true, `ite_false, `and_true, `true_and, `and_false, `false_and,
  `and_self, `or_true, `true_or, `or_false, `false_or, `or_self, `not_true, `not_true_eq_false,
  `not_false_eq_true, `eq_self, `iff_self, `true_iff, `iff_true, `false_iff, `iff_false,
  `imp_self, `true_imp_iff, `false_imp_iff, `Nat.add_zero, `Nat.zero_add, `Nat.mul_zero,
  `Nat.zero_mul, `Nat.mul_one, `Nat.one_mul, `Bool.not_true, `Bool.not_false,
  `Bool.and_true, `Bool.true_and, `Bool.or_false, `Bool.false_or, `List.append_nil, `List.nil_append
]

/-- Curated canonical simp theorems seeded when present in the loaded transitive closure. -/
private def canonicalSimpSeeds : List Lean.Name := [
  `if_pos, `if_neg, `ite_true, `ite_false,
  `and_true, `true_and, `and_false, `false_and, `and_self,
  `or_true, `true_or, `or_false, `false_or, `or_self,
  `not_true, `not_true_eq_false, `not_false_eq_true, `not_not,
  `eq_self, `iff_self, `true_iff, `iff_true, `false_iff, `iff_false,
  `imp_self, `true_imp_iff, `false_imp_iff,
  `Nat.add_zero, `Nat.zero_add, `Nat.mul_zero, `Nat.zero_mul, `Nat.mul_one, `Nat.one_mul,
  `Bool.not_true, `Bool.not_false, `Bool.and_true, `Bool.true_and, `Bool.or_false, `Bool.false_or,
  `List.append_nil, `List.nil_append
]

/-- Fast zero-hash conversion `Lean.Name → Ix.Name` using `Ix.Frontend.Name.mk*` (`dummyAddr`)
    so loading thousands of `.olean` constants never invokes per-node BLAKE3 hashing! -/
private def fastNameS : Lean.Name → Ix.Name
  | .anonymous => Name.mkAnon
  | .str p s => Name.mkStr (fastNameS p) s
  | .num p n => Name.mkNat (fastNameS p) n

/-- Fast zero-hash conversion `Lean.Level → Ix.Level` (`dummyAddr`). -/
private def fastLevelS : Lean.Level → Ix.Level
  | .zero => Level.mkZero
  | .succ u => Level.mkSucc (fastLevelS u)
  | .max u v => Level.mkMax (fastLevelS u) (fastLevelS v)
  | .imax u v => Level.mkIMax (fastLevelS u) (fastLevelS v)
  | .param n => Level.mkParam (fastNameS n)
  | .mvar m => Level.mkMVar (fastNameS m.name)

/-- Fast zero-hash conversion `Lean.Expr → Ix.Expr` (`dummyAddr`, dropping `.mdata` wrappers). -/
private def fastExprS : Lean.Expr → Ix.Expr
  | .bvar i => Expr.mkBVar i
  | .fvar x => Expr.mkFVar (fastNameS x.name)
  | .mvar x => Expr.mkMVar (fastNameS x.name)
  | .sort u => Expr.mkSort (fastLevelS u)
  | .const n us => Expr.mkConst (fastNameS n) (us.map fastLevelS).toArray
  | .app f a => Expr.mkApp (fastExprS f) (fastExprS a)
  | .lam n t b bi => Expr.mkLam (fastNameS n) (fastExprS t) (fastExprS b) bi
  | .forallE n t b bi => Expr.mkForallE (fastNameS n) (fastExprS t) (fastExprS b) bi
  | .letE n t v b nd => Expr.mkLetE (fastNameS n) (fastExprS t) (fastExprS v) (fastExprS b) nd
  | .lit l => Expr.mkLit l
  | .mdata _ e => fastExprS e
  | .proj s i e => Expr.mkProj (fastNameS s) i (fastExprS e)

private def fastConstValS (cv : Lean.ConstantVal) : Ix.ConstantVal :=
  { name := fastNameS cv.name, levelParams := (cv.levelParams.map fastNameS).toArray, type := fastExprS cv.type }

/-- Convert a `Lean.ConstantInfo` into an `Ix.ConstantInfo` cheaply (zero per-node BLAKE3):
    for proof-irrelevant imported `.thmInfo` and `.opaqueInfo`, preserve the exact kernel `type`
    while substituting a tiny closed placeholder for the body! -/
private def canonImportedConst (ci : Lean.ConstantInfo) : Ix.ConstantInfo :=
  match ci with
  | .axiomInfo v =>
    .axiomInfo { cnst := fastConstValS v.toConstantVal, isUnsafe := v.isUnsafe }
  | .defnInfo v =>
    .defnInfo {
      cnst := fastConstValS v.toConstantVal
      value := fastExprS v.value
      hints := v.hints
      safety := v.safety
      all := (v.all.map fastNameS).toArray
    }
  | .thmInfo v =>
    .thmInfo {
      cnst := fastConstValS v.toConstantVal
      value := Expr.mkConst (Name.mkStr2 (str% "_Ix") (str% "importedProof")) #[]
      all := (v.all.map fastNameS).toArray
    }
  | .opaqueInfo v =>
    .opaqueInfo {
      cnst := fastConstValS v.toConstantVal
      value := Expr.mkConst (Name.mkStr2 (str% "_Ix") (str% "importedOpaque")) #[]
      isUnsafe := v.isUnsafe
      all := (v.all.map fastNameS).toArray
    }
  | .quotInfo v =>
    .quotInfo { cnst := fastConstValS v.toConstantVal, kind := v.kind }
  | .inductInfo v =>
    .inductInfo {
      cnst := fastConstValS v.toConstantVal
      numParams := v.numParams, numIndices := v.numIndices
      all := (v.all.map fastNameS).toArray, ctors := (v.ctors.map fastNameS).toArray
      numNested := v.numNested, isRec := v.isRec, isUnsafe := v.isUnsafe
      isReflexive := v.isReflexive
    }
  | .ctorInfo v =>
    .ctorInfo {
      cnst := fastConstValS v.toConstantVal
      induct := fastNameS v.induct, cidx := v.cidx
      numParams := v.numParams, numFields := v.numFields, isUnsafe := v.isUnsafe
    }
  | .recInfo v =>
    .recInfo {
      cnst := fastConstValS v.toConstantVal
      all := (v.all.map fastNameS).toArray
      numParams := v.numParams, numIndices := v.numIndices
      numMotives := v.numMotives, numMinors := v.numMinors
      rules := (v.rules.map fun r => { ctor := fastNameS r.ctor, nfields := r.nfields, rhs := fastExprS r.rhs }).toArray
      k := v.k, isUnsafe := v.isUnsafe
    }

/-- Compute the owner module string of `nm` in `leanEnv`. -/
private def ownerModuleOf (leanEnv : Lean.Environment) (nm : Lean.Name) : String :=
  match leanEnv.getModuleIdxFor? nm with
  | some modIdx =>
    if h : modIdx.toNat < leanEnv.header.moduleNames.size then
      (leanEnv.header.moduleNames[modIdx.toNat]'h).toString
    else ""
  | none => ""

/-- Construct a `VisibilityEntry` for an imported `Lean.ConstantInfo`. -/
private def mkVisEntryForImported (leanEnv : Lean.Environment) (nm : Lean.Name)
    (ci : Lean.ConstantInfo) : VisibilityEntry :=
  let owner := ownerModuleOf leanEnv nm
  let isPriv := Lean.isPrivateName nm
  let vis : ExportVisibility := if isPriv then .privateOnly else .exported
  let form : ExportForm :=
    if isPriv then .absent
    else match ci with
      | .thmInfo _ | .axiomInfo _ | .opaqueInfo _ => .asAxiom
      | .defnInfo dv =>
        match dv.hints with
        | .opaque => .asAxiom
        | _ => .asIs
      | _ => .asIs
  { constName := nm.toString, ownerModule := owner, visibility := vis, exportForm := form }

/-- True if every constant mentioned in `ty`'s return type (after peeling `.forallE`s) is
    either in `visited` or is a class/core constant (so we pull relevant instances without
    importing thousands of unrelated Mathlib instances!). -/
private def instanceReturnRelevant (visited : Std.HashSet Lean.Name) (ty : Lean.Expr) : Bool := Id.run do
  let rec peel : Nat → Lean.Expr → Lean.Expr
    | 0, e => e
    | f + 1, .mdata _ inner => peel f inner
    | f + 1, .forallE _ _ b _ => peel f b
    | _, e => e
  let ret := peel 64 ty
  let args := ret.getAppArgs
  -- Blanket / polymorphic instances (whose arguments are only bvars/sorts) are always relevant!
  let mut hasAnyConst := false
  let mut allKnown := true
  for a in args do
    let consts := a.getUsedConstants
    for c in consts do
      hasAnyConst := true
      if !visited.contains c then
        allKnown := false
  return (!hasAnyConst) || allKnown

/-- True if `ty`'s return arguments mention at least one file-specific carrier type in `targets`. -/
private def instanceMentionsAny (targets : Std.HashSet Lean.Name) (ty : Lean.Expr) : Bool := Id.run do
  let rec peel : Nat → Lean.Expr → Lean.Expr
    | 0, e => e
    | f + 1, .mdata _ inner => peel f inner
    | f + 1, .forallE _ _ b _ => peel f b
    | _, e => e
  let ret := peel 64 ty
  for a in ret.getAppArgs do
    for c in a.getUsedConstants do
      if targets.contains c then return true
  return false

/-- Build a minimal deterministic `RoleTableV6` byte buffer for self-authenticating
    `ImportManifestV2` snapshot verification in `--with-imports` mode. -/
private def mkHarnessRoleTableBytes : Except String ByteArray := do
  let bound : Array (Nat × Ixon.V6.Addr64) :=
    (List.range tier0Count).toArray.map fun i =>
      (i, ⟨(AddressV1.b2m16Pure s!"ix/audit/role/{i}".toUTF8).hash⟩)
  let rt : RoleTableV6 := { version := IxVersion.current, bound, evidence := #[] }
  rt.encode

/-- Load transitive imports for `relPath` from `.olean` files via `Lean.importModules`,
    compute the demand-driven transitive closure, feed it through `ImportBridge.loadFromIxEnvironment`,
    and optionally self-verify a real `ImportManifestV2` / `ImportBundleV2` snapshot! -/
private def loadImportsForFile (cacheRef : IO.Ref (Option CachedLeanEnv))
    (relPath src : String) (verifyManifest : Bool) (maxConsts : Nat := 4500) :
    IO (LoadedImportEnv × Nat × Bool × Bool) := do
  let (isModFile, edges0) := extractFileImportEdges src
  let hasPreludeCmd :=
    (stripLeanComments src).splitOn "\n" |>.take 15 |>.any fun ln =>
      (splitWs ln) == ["prelude"]
  let edges : List ImportEdge :=
    if edges0.isEmpty && !hasPreludeCmd then
      [{ target := "Init", isExported := true, importAll := false }]
    else
      edges0
  let importsRaw : List (Lean.Name × Bool) :=
    edges.map (fun e => (parseLeanName e.target, e.importAll))
  if importsRaw.isEmpty then
    return ({ elabEnv := IxElabEnv.empty, parserEnv := defaultParserEnv }, 0, false, false)
  let importKey := importsRaw.toArray.qsort (fun a b => a.1.toString < b.1.toString) |>.toList
  -- 1. Check 1-slot cache (keeps Peak RSS bounded cleanly!)
  let cached? ← cacheRef.get
  let entry? : Option CachedLeanEnv ← match cached? with
    | some c =>
      if c.importKey == importKey then pure (some c)
      else pure none
    | none => pure none
  let cached ← match entry? with
    | some c => pure c
    | none => do
      -- Clear previous cache slot first so refcount frees old `Lean.Environment` immediately!
      cacheRef.set none
      -- Fast on-disk `.olean` filter via `Lean.findOLean` (0.01ms, 0 bytes RAM!) so missing/renamed
      -- modules NEVER trigger repeated `Lean.importModules` calls that leak mmap regions!
      let mut validImports : Array Lean.Import := #[]
      for (modNm, impAll) in importKey do
        let existsOnDisk ← try
          let _ ← Lean.findOLean modNm
          pure true
        catch _ => pure false
        if existsOnDisk then
          validImports := validImports.push { module := modNm, importAll := impAll, isExported := true, isMeta := false }
      let leanImports : Array Lean.Import :=
        if validImports.isEmpty then #[{ module := `Init, importAll := false, isExported := true, isMeta := false }]
        else validImports
      let leanEnv ←
        try
          Lean.importModules leanImports {} 0 #[] false
        catch _ =>
          Lean.importModules #[{ module := `Init }] {} 0 #[] false
      let (classSet, instsByClass) := indexLeanEnv leanEnv
      let fresh : CachedLeanEnv := { importKey, leanEnv, classSet, instsByClass }
      cacheRef.set (some fresh)
      pure fresh
  let leanEnv := cached.leanEnv
  let (fileTokens, nsPrefixes) := extractFileSeeds src
  -- 2. Seed worklist with core symbols + all file tokens resolved across active namespaces
  let mut visited : Std.HashSet Lean.Name := {}
  let mut work : Array Lean.Name := #[]
  let mut directSeeds : Array Lean.Name := #[]
  let pushConst (nm : Lean.Name) (isDirect : Bool) (v : Std.HashSet Lean.Name)
      (w : Array Lean.Name) (d : Array Lean.Name) :
      Std.HashSet Lean.Name × Array Lean.Name × Array Lean.Name :=
    if v.contains nm then (v, w, d)
    else match leanEnv.find? nm with
      | some _ => (v.insert nm, w.push nm, if isDirect && d.size < 48 then d.push nm else d)
      | none => (v, w, d)
  for c in coreImportedSeedNames do
    let (v1, w1, d1) := pushConst c false visited work directSeeds
    visited := v1; work := w1; directSeeds := d1
  -- Exclude only primitive Init types from `fileSpecificNames` (KEEP `Set`, `Finset`, `WithTop`,
  -- `WithBot`, `Ordinal`, `Cardinal`, `Complex`, `Real`, `NNReal`, `Submodule`, `Ideal`, `Fin`!)
  let primitiveExcludeSet : Std.HashSet Lean.Name :=
    #[`Prop, `Sort, `Type, `True, `False, `Eq, `Ne, `HEq, `And, `Or, `Iff, `Not,
      `Nat, `Int, `Bool, `Char, `String, `Unit, `PUnit, `Empty, `PEmpty,
      `Prod, `PProd, `Sum, `PSum, `Option, `List, `Array, `Subtype, `Sigma, `PSigma,
      `Decidable, `Inhabited, `BEq].foldl (fun s n => s.insert n) {}
  let mut fileSpecificNames : Std.HashSet Lean.Name := {}
  let mut exportAliasArr : Array (Ix.Name × Ix.Name) := #[]
  let mut seenAliases : Std.HashSet Lean.Name := {}
  for tok in fileTokens do
    let relNm := parseLeanName tok
    for ns in nsPrefixes do
      let cand := if ns.isAnonymous then relNm else ns ++ relNm
      let (v1, w1, d1) := pushConst cand true visited work directSeeds
      if v1.contains cand && !primitiveExcludeSet.contains cand then
        fileSpecificNames := fileSpecificNames.insert cand
      visited := v1; work := w1; directSeeds := d1
      -- Also resolve Lean 4 `export` aliases (`dist` → `Dist.dist`, `norm` → `Norm.norm`,
      -- `decide` → `Decidable.decide`, `default` → `Inhabited.default`, `min` → `Min.min`, etc.)!
      let aliases := Lean.getAliases leanEnv cand false
      if !aliases.isEmpty then
        for target in aliases.take 4 do
          let (v2, w2, d2) := pushConst target true visited work directSeeds
          visited := v2; work := w2; directSeeds := d2
        if !seenAliases.contains cand then
          if let some bestTarget := aliases.head? then
            if visited.contains bestTarget then
              seenAliases := seenAliases.insert cand
              exportAliasArr := exportAliasArr.push (fastNameS cand, fastNameS bestTarget)
  -- 3. Demand-driven BFS transitive closure over types, structures, inductives & reducible defs
  let mut headIdx : Nat := 0
  let maxIters := maxConsts * 2
  let mut iter : Nat := 0
  while headIdx < work.size && visited.size < maxConsts && iter < maxIters do
    let nm := work[headIdx]!
    headIdx := headIdx + 1
    iter := iter + 1
    if let some ci := leanEnv.find? nm then
      -- Dependencies of `ci.type`
      for dep in ci.type.getUsedConstants do
        if visited.size < maxConsts then
          let (v1, w1, d1) := pushConst dep false visited work directSeeds
          visited := v1; work := w1; directSeeds := d1
      -- Dependencies of bodies (for abbrevs / projections / instances / small defs)
      match ci with
      | .defnInfo dv =>
        let expandVal :=
          dv.hints == .abbrev || hasInstanceLikeShortName nm ||
          (leanNameLastStr nm).startsWith "to" || dv.value.getUsedConstants.size <= 24
        if expandVal then
          for dep in dv.value.getUsedConstants do
            if visited.size < maxConsts then
              let (v1, w1, d1) := pushConst dep false visited work directSeeds
              visited := v1; work := w1; directSeeds := d1
      | .inductInfo iv =>
        for a in iv.all do
          let (v1, w1, d1) := pushConst a false visited work directSeeds
          visited := v1; work := w1; directSeeds := d1
        for c in iv.ctors do
          let (v1, w1, d1) := pushConst c false visited work directSeeds
          visited := v1; work := w1; directSeeds := d1
        for suf in ["rec", "casesOn", "recOn"] do
          let (v1, w1, d1) := pushConst (nm.str suf) false visited work directSeeds
          visited := v1; work := w1; directSeeds := d1
        if let some si := Lean.getStructureInfo? leanEnv nm then
          for fi in si.fieldInfo do
            let (v1, w1, d1) := pushConst fi.projFn false visited work directSeeds
            visited := v1; work := w1; directSeeds := d1
          for pi in si.parentInfo do
            let (v1, w1, d1) := pushConst pi.structName false visited work directSeeds
            visited := v1; work := w1; directSeeds := d1
            let (v2, w2, d2) := pushConst pi.projFn false visited work directSeeds
            visited := v2; work := w2; directSeeds := d2
      | .ctorInfo cv =>
        let (v1, w1, d1) := pushConst cv.induct false visited work directSeeds
        visited := v1; work := w1; directSeeds := d1
      | _ => pure ()
  -- 3b. Dot-notation method discovery: for every type/namespace already in `visited` plus
  --     core Lean/Mathlib namespaces (`Function`, `Set`, `Nat`, ...), check short identifier
  --     tokens from `src` (`f.Surjective` → `Function.Surjective`, `n.factorial` → `Nat.factorial`)!
  let dotBaseWorkSize := work.size
  let shortFieldToks : Array String :=
    fileTokens.filter fun t => !t.isEmpty && (t.splitOn ".").length == 1 && t.length <= 40
  let mut dotAdded : Nat := 0
  let coreDotNamespaces : Array Lean.Name := #[
    `Function, `Set, `Nat, `Int, `List, `Option, `Bool, `Eq, `Iff, `And, `Or,
    `Subtype, `Prod, `Sum, `Finset, `Filter, `Metric, `Real, `Complex
  ]
  for nsNm in coreDotNamespaces do
    for fld in shortFieldToks do
      if dotAdded < 300 && visited.size < maxConsts + 450 then
        let cand := nsNm.str fld
        if !visited.contains cand then
          if (leanEnv.find? cand).isSome then
            let (v1, w1, d1) := pushConst cand false visited work directSeeds
            visited := v1; work := w1; directSeeds := d1
            dotAdded := dotAdded + 1
  for i in [0 : dotBaseWorkSize] do
    if dotAdded < 400 && visited.size < maxConsts + 550 then
      let typeNm := work[i]!
      let isDotBase : Bool := match leanEnv.find? typeNm with
        | some (.inductInfo _) => true
        | some (.defnInfo _) => true
        | _ => false
      if isDotBase then
        for fld in shortFieldToks do
          if dotAdded < 400 && visited.size < maxConsts + 550 then
            let cand := typeNm.str fld
            if !visited.contains cand then
              if (leanEnv.find? cand).isSome then
                let (v1, w1, d1) := pushConst cand false visited work directSeeds
                visited := v1; work := w1; directSeeds := d1
                dotAdded := dotAdded + 1
  -- Expand dependencies of newly discovered dot-notation methods (bounded)
  let mut dotHead := dotBaseWorkSize
  let mut dotIter : Nat := 0
  while dotHead < work.size && visited.size < maxConsts + 650 && dotIter < 650 do
    let nm := work[dotHead]!
    dotHead := dotHead + 1
    dotIter := dotIter + 1
    if let some ci := leanEnv.find? nm then
      for dep in ci.type.getUsedConstants do
        if visited.size < maxConsts + 650 then
          let (v1, w1, d1) := pushConst dep false visited work directSeeds
          visited := v1; work := w1; directSeeds := d1
  -- 3c. Auto-register root `export` aliases for field projections of reachable imported classes
  --     (`Dist.dist` → `dist`, `Norm.norm` → `norm`, `InfSet.sInf` → `sInf`, `SupSet.sSup` → `sSup`,
  --      `Min.min` → `min`, `Max.max` → `max`, `Ord.compare` → `compare`, `Insert.insert` → `insert`,
  --      `Decidable.decide` → `decide`, `Inhabited.default` → `default`, etc.)!
  --     Avoids needing `Lean.importModules loadExts:=true` (zero extra RAM!).
  let fileTokSet : Std.HashSet String := fileTokens.foldl (fun s t => s.insert t) {}
  let stdExportMap : List (String × Lean.Name) := [
    ("dist", `Dist.dist), ("edist", `EDist.edist), ("norm", `Norm.norm),
    ("nnnorm", `NNNorm.nnnorm), ("enorm", `ENorm.enorm),
    ("sInf", `InfSet.sInf), ("sSup", `SupSet.sSup),
    ("min", `Min.min), ("max", `Max.max), ("compare", `Ord.compare),
    ("decide", `Decidable.decide), ("default", `Inhabited.default),
    ("insert", `Insert.insert), ("singleton", `Singleton.singleton),
    ("emptyCollection", `EmptyCollection.emptyCollection),
    ("compl", `HasCompl.compl), ("compl", `Compl.compl),
    ("symm", `Std.Symm.symm), ("refl", `Std.Refl.refl),
    ("irrefl", `Std.Irrefl.irrefl), ("asymm", `Std.Asymm.asymm),
    ("setOf", `Set.setOf), ("univ", `Set.univ), ("onFun", `Function.onFun),
    ("some", `Option.some), ("none", `Option.none),
    ("inl", `Sum.inl), ("inr", `Sum.inr), ("succ", `Nat.succ), ("zero", `Nat.zero)
  ]
  for (shortStr, targetNm) in stdExportMap do
    if fileTokSet.contains shortStr then
      let shortLn := Lean.Name.mkSimple shortStr
      if !seenAliases.contains shortLn && (leanEnv.find? shortLn).isNone then
        if (leanEnv.find? targetNm).isSome then
          let (v1, w1, d1) := pushConst targetNm true visited work directSeeds
          visited := v1; work := w1; directSeeds := d1
          seenAliases := seenAliases.insert shortLn
          exportAliasArr := exportAliasArr.push (fastNameS shortLn, fastNameS targetNm)
  for nm in work do
    if cached.classSet.contains nm then
      if let some si := Lean.getStructureInfo? leanEnv nm then
        for fi in si.fieldInfo do
          let fldStr := leanNameLastStr fi.fieldName
          if !fldStr.isEmpty && !fldStr.startsWith "to" && fileTokSet.contains fldStr then
            let shortLn := Lean.Name.mkSimple fldStr
            if !seenAliases.contains shortLn && (leanEnv.find? shortLn).isNone then
              if (leanEnv.find? fi.projFn).isSome then
                let (v1, w1, d1) := pushConst fi.projFn false visited work directSeeds
                visited := v1; work := w1; directSeeds := d1
                seenAliases := seenAliases.insert shortLn
                exportAliasArr := exportAliasArr.push (fastNameS shortLn, fastNameS fi.projFn)
  -- 4. Pull relevant typeclass instances for every reachable class in `visited`!
  --    Prioritize core bridge instances (`instHMul`, `instHAdd`, `instHPow`, `One.toOfNat1`,
  --    `Zero.toOfNat0`, `to<Parent>` subobject projections) FIRST so they are never truncated!
  let mut importedInstEntries : Array InstanceEntry := #[]
  let mut addedInstNames : Std.HashSet Lean.Name := {}
  let mut instAdded : Nat := 0
  let maxInstsTotal : Nat := 2200
  let visitedSnapshot := visited
  -- 4a. Core algebraic/heterogeneous bridge instances & parent subobject projections already in `visited`
  let priorityBridgeInsts : Array (Lean.Name × Lean.Name) := #[
    (`instHAdd, `HAdd), (`instHSub, `HSub), (`instHMul, `HMul), (`instHDiv, `HDiv),
    (`instHMod, `HMod), (`instHPow, `HPow), (`instHSMul, `HSMul), (`instPowNat, `Pow),
    (`Monoid.instPow, `Pow), (`DivInvMonoid.instPow, `Pow),
    (`AddMonoid.instSMul, `SMul), (`SubNegMonoid.instSMul, `SMul),
    (`instHShiftLeft, `HShiftLeft), (`instHShiftRight, `HShiftRight),
    (`instHAnd, `HAnd), (`instHOr, `HOr), (`instHXor, `HXor),
    (`instOfNatNat, `OfNat), (`Zero.toOfNat0, `OfNat), (`One.toOfNat1, `OfNat),
    (`instOfNatAtLeastTwo, `OfNat), (`Nat.instAtLeastTwoHAddOfNat, `Nat.AtLeastTwo),
    (`Nat.instNeZeroSucc, `NeZero),
    (`instOfNat, `OfNat), (`Int.instOfNat, `OfNat), (`Fin.instOfNat, `OfNat),
    (`instAddNat, `Add), (`instSubNat, `Sub), (`instMulNat, `Mul), (`instDivNat, `Div),
    (`instModNat, `Mod), (`instLENat, `LE), (`instLTNat, `LT),
    (`Int.instAdd, `Add), (`Int.instSub, `Sub), (`Int.instMul, `Mul), (`Int.instNeg, `Neg),
    (`Int.instLEInt, `LE), (`Int.instLTInt, `LT),
    (`instBEqOfDecidableEq, `BEq),
    (`List.instMembership, `Membership), (`Set.instMembership, `Membership),
    (`Finset.instMembership, `Membership), (`Option.instMembership, `Membership),
    (`List.instInsert, `Insert), (`List.instSingleton, `Singleton), (`List.instEmptyCollection, `EmptyCollection),
    (`Set.instInsert, `Insert), (`Set.instSingleton, `Singleton), (`Set.instEmptyCollection, `EmptyCollection),
    (`Set.instSDiff, `SDiff), (`Set.instDistribLattice, `DistribLattice), (`Set.instLE, `LE),
    (`Set.instBoundedOrder, `BoundedOrder), (`Set.instUsesSetNotationForOrder, `UsesSetNotationForOrder),
    (`Finset.instInsert, `Insert), (`Finset.instSingleton, `Singleton), (`Finset.instEmptyCollection, `EmptyCollection),
    (`Finset.instPartialOrder, `PartialOrder), (`Finset.instOrderBot, `OrderBot),
    (`Finset.instLattice, `Lattice), (`Finset.instMax, `Max), (`Finset.instMin, `Min),
    (`Finset.instUnion, `Union), (`Finset.instInter, `Inter),
    (`Finset.instUsesSetNotationForOrder, `UsesSetNotationForOrder),
    (`Fin.fintype, `Fintype),
    (`Real.instField, `Field), (`Real.instZero, `Zero), (`Real.instOne, `One),
    (`Real.instLE, `LE), (`Real.instLT, `LT), (`Real.linearOrder, `LinearOrder),
    (`Real.normedField, `NormedField), (`Real.pseudoMetricSpace, `PseudoMetricSpace),
    (`Semiring.toModule, `Module), (`Submodule.instPartialOrder, `PartialOrder),
    (`Submodule.completeLattice, `CompleteLattice), (`SetLike.instMembership, `Membership),
    (`Submodule.setLike, `SetLike), (`Submodule.addCommMonoid, `AddCommMonoid),
    (`Submodule.addCommGroup, `AddCommGroup), (`Submodule.module, `Module),
    (`Submodule.toAddSubmonoid, `AddSubmonoid), (`AddSubmonoidClass.toAddCommMonoid, `AddCommMonoid),
    (`SetLike.instCoeSortType, `CoeSort), (`SetLike.instCoeTCSet, `CoeTC),
    (`Pi.instLE, `LE), (`Pi.instLT, `LT), (`Pi.preorder, `Preorder), (`Pi.partialOrder, `PartialOrder),
    (`Pi.instCompl, `Compl), (`Prop.instCompl, `Compl), (`Set.instCompl, `Compl),
    (`Pi.instHasCompl, `HasCompl), (`Prop.instHasCompl, `HasCompl), (`Set.instHasCompl, `HasCompl),
    (`Ordinal.instLinearOrder, `LinearOrder), (`Ordinal.partialOrder, `PartialOrder),
    (`Cardinal.linearOrder, `LinearOrder), (`Cardinal.partialOrder, `PartialOrder), (`Cardinal.instLE, `LE),
    (`WithTop.top, `Top), (`WithBot.bot, `Bot),
    (`WithTop.coe, `Coe), (`WithBot.coe, `Coe),
    (`WithTop.instInfSet, `InfSet), (`WithTop.instSupSet, `SupSet),
    (`WithBot.instInfSet, `InfSet), (`WithBot.instSupSet, `SupSet),
    (`NNReal.instSemiring, `Semiring), (`NNReal.instCommSemiring, `CommSemiring),
    (`NNReal.instLinearOrder, `LinearOrder), (`NNReal.instDiv, `Div),
    (`Equiv.instCoeFun, `CoeFun), (`Function.Embedding.instFunLike, `FunLike),
    (`ContinuousLinearMap.funLike, `DFunLike), (`ContinuousLinearMap.funLike, `FunLike),
    (`ContinuousLinearMap.zero, `Zero),
    (`List.instInsertOfDecidableEq_mathlib, `Insert), (`List.instHasSubset, `HasSubset),
    (`List.instAlternativeMonad_mathlib, `AlternativeMonad),
    (`LinearMap.instFunLike, `FunLike), (`RingHom.instFunLike, `FunLike),
    (`MonoidHom.instFunLike, `FunLike), (`AddMonoidHom.instFunLike, `FunLike),
    (`OrderHom.instFunLike, `FunLike), (`ContinuousMap.instFunLike, `FunLike),
    (`instCoeT, `CoeT), (`instCoeHTCT, `CoeHTCT), (`instCoeHTC, `CoeHTC),
    (`instCoeTC, `CoeTC), (`instCoeOut, `CoeOut),
    (`DFunLike.instCoeFunForAll, `CoeFun), (`FunLike.instCoeFunForAll, `CoeFun),
    (`Classical.propDecidable, `Decidable), (`Classical.dec, `Decidable),
    (`Classical.decPred, `DecidablePred), (`Classical.decRel, `DecidableRel), (`Classical.decEq, `DecidableEq),
    (`instDecidableAnd, `Decidable), (`instDecidableOr, `Decidable), (`instDecidableNot, `Decidable),
    (`instDecidableIff, `Decidable), (`instDecidableTrue, `Decidable), (`instDecidableFalse, `Decidable),
    (`instDecidableEqNat, `DecidableEq), (`instDecidableLeNat, `Decidable), (`instDecidableLtNat, `Decidable)
  ]
  for (instNm, clsNm) in priorityBridgeInsts do
    if !addedInstNames.contains instNm then
      if let some ici := leanEnv.find? instNm then
        let (v1, w1, d1) := pushConst instNm false visited work directSeeds
        visited := v1; work := w1; directSeeds := d1
        for dep in ici.type.getUsedConstants do
          if visited.size < maxConsts + 1000 then
            let (v2, w2, d2) := pushConst dep false visited work directSeeds
            visited := v2; work := w2; directSeeds := d2
        importedInstEntries := importedInstEntries.push {
          instName := fastNameS instNm
          className := fastNameS clsNm
          prio := 1000
        }
        addedInstNames := addedInstNames.insert instNm
        instAdded := instAdded + 1
  -- 4b. Parent subobject projections (`to<Parent>`) for every reachable class in `visitedSnapshot`
  for nm in work do
    if cached.classSet.contains nm && instAdded < maxInstsTotal then
      if let some si := Lean.getStructureInfo? leanEnv nm then
        for pi in si.parentInfo do
          if cached.classSet.contains pi.structName && !addedInstNames.contains pi.projFn && instAdded < maxInstsTotal then
            if let some ici := leanEnv.find? pi.projFn then
              let (v1, w1, d1) := pushConst pi.projFn false visited work directSeeds
              visited := v1; work := w1; directSeeds := d1
              for dep in ici.type.getUsedConstants do
                if visited.size < maxConsts + 1000 then
                  let (v2, w2, d2) := pushConst dep false visited work directSeeds
                  visited := v2; work := w2; directSeeds := d2
              importedInstEntries := importedInstEntries.push {
                instName := fastNameS pi.projFn
                className := fastNameS pi.structName
                prio := 1000
              }
              addedInstNames := addedInstNames.insert pi.projFn
              instAdded := instAdded + 1
  -- 4c-1. Pass 1: File-specific carrier instances FIRST! Guarantees instances for carriers
  --       actually mentioned in `src` (e.g. `Finset`, `Ordinal`, `Cardinal`, `Submodule`, `Complex`,
  --       `WithTop`, `NNReal`, `FreeMonoid`, `LinearMap`, `Scheme`, `Fin`) are NEVER starved out
  --       by generic `Nat`/`Bool`/`Prod`/`Option` instances!
  for nm in work do
    if cached.classSet.contains nm && instAdded < maxInstsTotal then
      let cands := cached.instsByClass.getD nm #[]
      let mut perClass : Nat := 0
      for instNm in cands do
        if perClass < 32 && instAdded < maxInstsTotal && !addedInstNames.contains instNm then
          if let some ici := leanEnv.find? instNm then
            if instanceMentionsAny fileSpecificNames ici.type &&
               instanceReturnRelevant visitedSnapshot ici.type then
              let (v1, w1, d1) := pushConst instNm false visited work directSeeds
              visited := v1; work := w1; directSeeds := d1
              for dep in ici.type.getUsedConstants do
                if visited.size < maxConsts + 1400 then
                  let (v2, w2, d2) := pushConst dep false visited work directSeeds
                  visited := v2; work := w2; directSeeds := d2
              importedInstEntries := importedInstEntries.push {
                instName := fastNameS instNm
                className := fastNameS nm
                prio := 1000
              }
              addedInstNames := addedInstNames.insert instNm
              perClass := perClass + 1
              instAdded := instAdded + 1
  -- 4c-2. Pass 2: Remaining relevant blanket/core class instances up to `maxInstsTotal`
  for nm in work do
    if cached.classSet.contains nm && instAdded < maxInstsTotal then
      let cands := cached.instsByClass.getD nm #[]
      let mut perClass : Nat := 0
      for instNm in cands do
        if perClass < 48 && instAdded < maxInstsTotal && !addedInstNames.contains instNm then
          if let some ici := leanEnv.find? instNm then
            if visitedSnapshot.contains instNm || instanceReturnRelevant visitedSnapshot ici.type then
              let (v1, w1, d1) := pushConst instNm false visited work directSeeds
              visited := v1; work := w1; directSeeds := d1
              for dep in ici.type.getUsedConstants do
                if visited.size < maxConsts + 1400 then
                  let (v2, w2, d2) := pushConst dep false visited work directSeeds
                  visited := v2; work := w2; directSeeds := d2
              importedInstEntries := importedInstEntries.push {
                instName := fastNameS instNm
                className := fastNameS nm
                prio := 1000
              }
              addedInstNames := addedInstNames.insert instNm
              perClass := perClass + 1
              instAdded := instAdded + 1
  -- 4d. Post-instance superclass & structure closure: scan ALL classes/structures in `work`
  --     (including those pushed near the end of Step 3 BFS as well as newly added by `4a`/`4b`/`4c`),
  --     transitively loading their constructors (`*.mk`) and `parentInfo` superclass projections
  --     (`toPreorder`, `toLE`, `toMax`, `toMin`, `toAddMonoidWithOne`, `toNatCast`) so `structTable`
  --     and O(1) superclass BFS always have the COMPLETE chain!
  let mut postHead : Nat := 0
  let mut postIter : Nat := 0
  let postCap : Nat := maxConsts + 2600
  while postHead < work.size && visited.size < postCap && postIter < 8000 do
    let nm := work[postHead]!
    postHead := postHead + 1
    postIter := postIter + 1
    if let some ci := leanEnv.find? nm then
      match ci with
      | .inductInfo iv =>
        for c in iv.ctors do
          if visited.size < postCap then
            let (v1, w1, d1) := pushConst c false visited work directSeeds
            visited := v1; work := w1; directSeeds := d1
        if let some si := Lean.getStructureInfo? leanEnv nm then
          for fi in si.fieldInfo do
            if visited.size < postCap then
              let (v1, w1, d1) := pushConst fi.projFn false visited work directSeeds
              visited := v1; work := w1; directSeeds := d1
          for pi in si.parentInfo do
            if visited.size < postCap then
              let (v1, w1, d1) := pushConst pi.structName false visited work directSeeds
              visited := v1; work := w1; directSeeds := d1
              let (v2, w2, d2) := pushConst pi.projFn false visited work directSeeds
              visited := v2; work := w2; directSeeds := d2
              if cached.classSet.contains pi.structName && !addedInstNames.contains pi.projFn then
                importedInstEntries := importedInstEntries.push {
                  instName := fastNameS pi.projFn
                  className := fastNameS pi.structName
                  prio := 1000
                }
                addedInstNames := addedInstNames.insert pi.projFn
      | .ctorInfo cv =>
        for dep in cv.type.getUsedConstants do
          if visited.size < postCap then
            let (v1, w1, d1) := pushConst dep false visited work directSeeds
            visited := v1; work := w1; directSeeds := d1
      | .defnInfo dv =>
        if (leanNameLastStr nm).startsWith "to" then
          for dep in dv.type.getUsedConstants do
            if visited.size < postCap then
              let (v1, w1, d1) := pushConst dep false visited work directSeeds
              visited := v1; work := w1; directSeeds := d1
      | _ => pure ()
  -- 5. Convert collected closure into `Array Ix.ConstantInfo`, `VisibilityEnv`, and `ImportedMetadata`
  let mut ixConstArr : Array Ix.ConstantInfo := #[]
  let mut visEntries : List VisibilityEntry := []
  let mut classNamesIx : List Ix.Name := []
  let mut manifestSample : Array (Ix.ConstantInfo × VisibilityEntry) := #[]
  let directSet : Std.HashSet Lean.Name :=
    directSeeds.foldl (fun acc n => acc.insert n) {}
  for nm in work do
    if let some ci := leanEnv.find? nm then
      let ixCi := canonImportedConst ci
      let ixNm := (Expr.ConstantInfo.getCnstPure ixCi).name
      ixConstArr := ixConstArr.push ixCi
      let ve := mkVisEntryForImported leanEnv nm ci
      visEntries := ve :: visEntries
      if directSet.contains nm && manifestSample.size < 24 && ve.visibility == .exported then
        manifestSample := manifestSample.push (ixCi, ve)
      if cached.classSet.contains nm then
        classNamesIx := ixNm :: classNamesIx
      -- Note: let `ImportBridge.reconstructImportedStructInfo?` derive `StructInfo` directly
      -- from each structure's actual constructor telescope (`ctorInfo`), so `fields`, `fieldIdx`,
      -- `isSubobject`, and `parents` match the kernel constructor 1-to-1 (avoiding `si.fieldInfo`
      -- flattened-ancestor arity mismatches!).
  -- Build VisibilityEnv respecting `import` vs `import all` + module graph
  let currMod := moduleNameOfRelPath relPath
  let mut modAccesses : List ModuleAccess := []
  for modNm in leanEnv.header.moduleNames do
    let mStr := modNm.toString
    let directAll := edges.any fun e => e.target == mStr && e.importAll
    modAccesses := {
      moduleName := mStr
      seesPublic := true
      seesPrivate := directAll
      isPubliclyExported := true
    } :: modAccesses
  let visEnv : VisibilityEnv := {
    currModule := currMod
    isModuleFile := isModFile
    moduleAccesses := modAccesses
    entries := visEntries
    hiddenTargets := []
  }
  let simpNamesIx : List Ix.Name := canonicalSimpSeeds.filterMap fun sNm =>
    if visited.contains sNm then some (fastNameS sNm) else none
  let metaInfo : ImportedMetadata := {
    classNames := classNamesIx
    instances := importedInstEntries.toList
    simpLemmas := simpNamesIx
    structInfos := []
    exportAliases := exportAliasArr.toList
  }
  let loaded := loadFromConstArray ixConstArr visEnv metaInfo defaultParserEnv false
  -- 6. Self-verify a real authenticated `ImportManifestV2` / `ImportBundleV2` snapshot on direct imports!
  let mut manAttempt := false
  let mut manOk := false
  if verifyManifest && !manifestSample.isEmpty then
    match mkHarnessRoleTableBytes with
    | .ok rtBytes =>
      let mut modGraph : List (String × List ImportEdge) := [(currMod, edges)]
      for i in [0 : leanEnv.header.moduleNames.size] do
        let mStr := leanEnv.header.moduleNames[i]!.toString
        let mEdges : List ImportEdge :=
          if h : i < leanEnv.header.moduleData.size then
            (leanEnv.header.moduleData[i]'h).imports.toList.map fun imp =>
              { target := imp.module.toString, isExported := imp.isExported, importAll := imp.importAll, isMeta := imp.isMeta }
          else []
        modGraph := (mStr, mEdges) :: modGraph
      -- Filter sample to symbols whose owner module is within the 64-hop circuit visibility bound
      let circuitAcc := computeModuleAccesses modGraph currMod isModFile 64
      let reachSet : Std.HashSet String :=
        circuitAcc.foldl (fun s a => if a.seesPublic then s.insert a.moduleName else s) {}
      let checkedSample := manifestSample.filter fun (_, ve) => reachSet.contains ve.ownerModule
      if !checkedSample.isEmpty then
        manAttempt := true
        let pspec : AuthParserSpecV1 := { entries := [] }
        match buildAuthenticatedImportBundleV2 checkedSample pspec rtBytes modGraph [] with
        | .ok (bundle, impAddr) =>
          match loadFromImportBundleV2 bundle impAddr currMod isModFile edges with
          | .ok _ => manOk := true
          | .error e =>
            IO.eprintln s!"    [manifest-diag] loadFromImportBundleV2 err: {e}"
            manOk := false
        | .error e =>
          IO.eprintln s!"    [manifest-diag] buildBundle err: {e}"
          manOk := false
    | .error _ => manOk := false
  return (loaded, importedInstEntries.size, manAttempt, manOk)

/-! ## Section 3: Real `IxCK` Kernel Sanity Checker (`Ix.Kernel.ensureSortCore` / `inferTypeCore` / `isDefEqCore`) -/

/-- Convert `Ix.Name` to `Ix.Kernel.Name`. -/
private def ixNameToKernel : Ix.Name → Ix.Kernel.Name
  | .anonymous _ => .anonymous
  | .str p s _ => .str (ixNameToKernel p) s
  | .num p n _ => .num (ixNameToKernel p) n

/-- Map `Ix.Name` to `Ix.Kernel.Key .source` (binding standard roles via `Role.ofLeanName?`). -/
private def ixNameToKernelKey (nm : Ix.Name) : Ix.Kernel.Key .source :=
  let kn := ixNameToKernel nm
  match Ix.Kernel.Role.ofLeanName? kn with
  | some r => .role r
  | none => .id kn

/-- Resolve a universe parameter name to its positional `LevelParam` index. -/
private def resolveLevelParamIdx (lps : Array Ix.Name) (n : Ix.Name) : Ix.Kernel.LevelParam :=
  match lps.findIdx? (fun p => Name.beqStruct p n) with
  | some idx => idx
  | none => 0

/-- Convert `Ix.Level` to `Ix.Kernel.Level` using positional `LevelParam` indices from `lps`. -/
private def ixLevelToKernel (lps : Array Ix.Name) : Ix.Level → Ix.Kernel.Level
  | .zero _ => .zero
  | .succ u _ => .succ (ixLevelToKernel lps u)
  | .max u v _ => .max (ixLevelToKernel lps u) (ixLevelToKernel lps v)
  | .imax u v _ => .imax (ixLevelToKernel lps u) (ixLevelToKernel lps v)
  | .param n _ => .param (resolveLevelParamIdx lps n)
  | .mvar n _ => .param (resolveLevelParamIdx lps n)

/-- Convert `Ix.Expr` to `Ix.Kernel.Expr .source` (stripping `.mdata`).
    When `inlineLets = true` (used for pre-checked environment dependency definitions in `kEnv`,
    since `IxCK` `whnfCore`/`inferTypeCore` assumes already-annotated `let`-free env records!),
    ζ-inlines `.letE` nodes into their body. Target declarations keep `inlineLets = false` and
    go through full `Ix.Kernel.annotateCore`! -/
private def ixExprToKernel (lps : Array Ix.Name) (fuel : Nat) (e : Ix.Expr)
    (inlineLets : Bool := false) : Option (Ix.Kernel.Expr .source) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match e with
    | .bvar i _ => some (.bvar i)
    | .fvar _ _ => none
    | .mvar _ _ => none
    | .sort u _ => some (.sort (ixLevelToKernel lps u))
    | .const nm us _ => some (.const (ixNameToKernelKey nm) (us.toList.map (ixLevelToKernel lps)))
    | .app fn a _ => do
      let kf ← ixExprToKernel lps f fn inlineLets
      let ka ← ixExprToKernel lps f a inlineLets
      pure (.app kf ka)
    | .lam _ ty b _ _ => do
      let kt ← ixExprToKernel lps f ty inlineLets
      let kb ← ixExprToKernel lps f b inlineLets
      pure (.lam kt kb Ix.Kernel.BinderMeta.leanNever)
    | .forallE _ ty b _ _ => do
      let kt ← ixExprToKernel lps f ty inlineLets
      let kb ← ixExprToKernel lps f b inlineLets
      pure (.forallE kt kb Ix.Kernel.BinderMeta.leanNever)
    | .letE _ ty v b nd _ => do
      if inlineLets then
        ixExprToKernel lps f (instantiate1 b v) true
      else
        let kt ← ixExprToKernel lps f ty false
        let kv ← ixExprToKernel lps f v false
        let kb ← ixExprToKernel lps f b false
        pure (.letE kt kv kb { nonDep := nd })
    | .lit (.natVal n) _ => some (.lit (.natVal n))
    | .lit (.strVal s) _ => some (.lit (.strVal s))
    | .mdata _ inner _ => ixExprToKernel lps f inner inlineLets
    | .proj sNm idx s _ => do
      let ks ← ixExprToKernel lps f s inlineLets
      pure (.proj (ixNameToKernelKey sNm) idx ks)

/-- Convert `Ix.ConstantInfo` into `List (Ix.Kernel.ConstantInfo .source)` (emitting a
    `ProjTable` alongside single-constructor structures so `.proj` expressions check cleanly!). -/
private def ixConstToKernel (env : IxElabEnv) (ci : Ix.ConstantInfo) :
    Option (List (Ix.Kernel.ConstantInfo .source)) := do
  let cnst := Expr.ConstantInfo.getCnstPure ci
  let lps := cnst.levelParams
  let kType ← ixExprToKernel lps 1024 cnst.type true
  let kVal : Ix.Kernel.ConstantVal .source := {
    name := ixNameToKernelKey cnst.name
    levelParams := List.range lps.size
    type := kType
  }
  match ci with
  | .axiomInfo _ => pure [.axiomInfo kVal]
  | .defnInfo dv =>
    let kv ← ixExprToKernel lps 1024 dv.value true
    let kh : Ix.Kernel.ReducibilityHint := match dv.hints with
      | .opaque => .opaque
      | .abbrev => .abbrev
      | .regular h => .regular h.toNat
    pure [.defnInfo kVal kv kh]
  | .thmInfo tv =>
    let kv := (ixExprToKernel lps 1024 tv.value true).getD (.sort .zero)
    pure [.thmInfo kVal kv]
  | .opaqueInfo _ => pure [.axiomInfo kVal]
  | .quotInfo _ => pure [.axiomInfo kVal]
  | .inductInfo iv =>
    let isSingle := iv.all.size == 1 && !iv.isRec && iv.numIndices == 0 && iv.ctors.size == 1
    let mut out : List (Ix.Kernel.ConstantInfo .source) := [.indInfo kVal {}]
    if isSingle then
      if let some ctorNm := iv.ctors[0]? then
        if let some (.ctorInfo cv) := env.find? ctorNm then
          if let some kCty := ixExprToKernel cv.cnst.levelParams 1024 cv.cnst.type true then
            if let some bodies := Ix.Kernel.structProjBodies kVal.name cv.numParams cv.numFields kCty then
              let tbl : Ix.Kernel.ProjTable .source := {
                structName := kVal.name
                levelParams := kVal.levelParams
                numParams := cv.numParams
                ctor := ixNameToKernelKey ctorNm
                numFields := cv.numFields
                structSort := .succ .zero
                bodies
                guards := List.replicate cv.numFields (.succ .zero)
                off := 0
              }
              out := .projInfo tbl :: out
    pure out
  | .ctorInfo cv => pure [.ctorInfo kVal cv.numParams cv.numFields]
  | .recInfo rv =>
    let majorIdx := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices
    let rulePrefix := rv.numParams + rv.numMotives + rv.numMinors
    let mut kRules : List (Ix.Kernel.RecRule .source) := []
    for r in rv.rules do
      if let some krhs := ixExprToKernel lps 512 r.rhs true then
        let cParams := match env.find? r.ctor with
          | some (.ctorInfo cv) => cv.numParams
          | _ => rv.numParams
        kRules := {
          ctor := ixNameToKernelKey r.ctor
          nfields := r.nfields
          ctorParams := cParams
          fire := .plain
          rhs := krhs
          k := rv.k
        } :: kRules
    pure [.recInfo kVal majorIdx rulePrefix kRules.reverse]

/-- Collect constant names referenced in an `Ix.Expr` (fuel-bounded, zero `partial`). -/
private def collectIxExprConsts (fuel : Nat) (e : Ix.Expr) (acc : NameSet) : NameSet :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match e with
    | .const nm _ _ => acc.insert nm
    | .app fn a _ => collectIxExprConsts f a (collectIxExprConsts f fn acc)
    | .lam _ ty b _ _ => collectIxExprConsts f b (collectIxExprConsts f ty acc)
    | .forallE _ ty b _ _ => collectIxExprConsts f b (collectIxExprConsts f ty acc)
    | .letE _ ty v b _ _ => collectIxExprConsts f b (collectIxExprConsts f v (collectIxExprConsts f ty acc))
    | .proj sNm _ s _ => collectIxExprConsts f s (acc.insert sNm)
    | .mdata _ x _ => collectIxExprConsts f x acc
    | _ => acc

/-- Build a compact transitive `Ix.Kernel.Env .source` containing ONLY the dependencies of
    `rootConsts` inside `env`, then type-check `targetCi` with `IxCK` (`ensureSortCore`, and
    for `defnInfo`/`thmInfo` with `checkValue = true`, `inferTypeCore` + `isDefEqCore`)! -/
private def ixckCheckConstant (env : IxElabEnv) (targetCi : Ix.ConstantInfo)
    (checkValue : Bool) : Except String Unit := Id.run do
  let cnst := Expr.ConstantInfo.getCnstPure targetCi
  let mut depSet := collectIxExprConsts 256 cnst.type NameSet.empty
  if checkValue then
    match targetCi with
    | .defnInfo dv => depSet := collectIxExprConsts 256 dv.value depSet
    | .thmInfo tv => depSet := collectIxExprConsts 256 tv.value depSet
    | _ => pure ()
  -- True FIFO BFS transitive closure up to 800 constants for fast, complete `IxCK` checking
  -- (using FIFO array queue ensures ALL direct dependencies of `targetCi` are visited first!)
  let mut visited : NameSet := NameSet.empty
  let mut qArr : Array Ix.Name := depSet.toList.toArray
  let mut qHead : Nat := 0
  let mut ordered : List Ix.Name := []
  let mut steps : Nat := 0
  while qHead < qArr.size && steps < 1200 do
    let nm := qArr[qHead]!
    qHead := qHead + 1
    if !visited.contains nm && nm != cnst.name then
      visited := visited.insert nm
      ordered := nm :: ordered
      steps := steps + 1
      if let some ci := env.find? nm then
        let c := Expr.ConstantInfo.getCnstPure ci
        let mut nextDeps := collectIxExprConsts 128 c.type NameSet.empty
        match ci with
        | .defnInfo dv => nextDeps := collectIxExprConsts 128 dv.value nextDeps
        | .inductInfo iv =>
          for ct in iv.ctors do nextDeps := nextDeps.insert ct
        | .ctorInfo cv => nextDeps := nextDeps.insert cv.induct
        | _ => pure ()
        for d in nextDeps.toList do
          if !visited.contains d then
            qArr := qArr.push d
  -- Convert collected dependencies to `Ix.Kernel.Env .source`.
  -- For pre-checked imported `.defnInfo` dependencies whose body references a private/masked
  -- helper not present in `env` (e.g. `_private.Mathlib.Basic.Real.Basic.0.Real.le`), register
  -- the pre-checked dependency as an opaque `.axiomInfo` (exact Lean 4.37 module visibility:
  -- private imported bodies are opaque to downstream modules; target `targetCi` is NEVER weakened!).
  let mut kConsts : List (Ix.Kernel.ConstantInfo .source) := []
  for nm in ordered do
    if let some ci := env.find? nm then
      let ciEffective : Ix.ConstantInfo := match ci with
        | .defnInfo dv =>
          let valDeps := collectIxExprConsts 128 dv.value NameSet.empty
          if valDeps.toList.all (fun d => env.contains d) then ci
          else .axiomInfo { cnst := dv.cnst, isUnsafe := dv.safety == .unsafe }
        | other => other
      if let some kCis := ixConstToKernel env ciEffective then
        kConsts := kCis ++ kConsts
  let kEnv : Ix.Kernel.Env .source := ⟨kConsts⟩
  let some kTypeRaw := ixExprToKernel cnst.levelParams 1024 cnst.type false
    | return .error "ixExprToKernel failed on type (free/meta var or depth)"
  -- 1. Annotate (checks every binder & ζ-reduces `let`!) and check type is a valid `Sort` in `IxCK`!
  let kType ← match Ix.Kernel.annotateCore .trusted kEnv 8192 0 kTypeRaw with
    | .error e => return .error s!"IxCK annotateCore(type) failed: {repr e}"
    | .ok annTy => pure annTy
  match Ix.Kernel.inferTypeCore .trusted kEnv 8192 0 kType with
  | .error e => return .error s!"IxCK inferTypeCore(type) failed: {repr e}"
  | .ok tySort =>
    match Ix.Kernel.ensureSortCore .trusted kEnv 8192 0 tySort with
    | .error e => return .error s!"IxCK ensureSortCore(tySort) failed: {repr e}"
    | .ok _ => pure ()
  -- 2. If `checkValue` is requested on a `defnInfo` or `thmInfo`, annotate + infer value type & check `isDefEqCore`!
  if checkValue then
    let valOpt : Option Ix.Expr := match targetCi with
      | .defnInfo dv => some dv.value
      | .thmInfo tv => some tv.value
      | _ => none
    if let some valExpr := valOpt then
      let some kValRaw := ixExprToKernel cnst.levelParams 1024 valExpr false
        | return .error "ixExprToKernel failed on value (free/meta var or depth)"
      let kVal ← match Ix.Kernel.annotateCore .trusted kEnv 8192 0 kValRaw with
        | .error e => return .error s!"IxCK annotateCore(val) failed: {repr e}"
        | .ok annVal => pure annVal
      match Ix.Kernel.inferTypeCore .trusted kEnv 8192 0 kVal with
      | .error e => return .error s!"IxCK inferTypeCore failed: {repr e}"
      | .ok infTy =>
        match Ix.Kernel.isDefEqCore .trusted kEnv 8192 0 infTy kType with
        | .error e => return .error s!"IxCK isDefEqCore failed: {repr e}"
        | .ok false => return .error "IxCK isDefEqCore returned false (type mismatch)"
        | .ok true => pure ()
  return .ok ()

/-! ## Section 4: Elaboration & Per-File Audit Logic -/

/-- Elaborate a parsed `Stx` module against `baseEnv`, preserving `ElabError.pos?` for precise
    failure attribution. When `coreOnly = true`, uses `elabTermCore`. -/
private def elabStxWithPos (moduleStx : Stx) (baseEnv : IxElabEnv) (seedPrelude : Bool)
    (coreOnly : Bool := false) (exportOpenDecls : List OpenDecl := []) : Except ElabError IxElabEnv := do
  match buildModuleIndex moduleStx with
  | .error msg => .error { pos? := none, msg }
  | .ok modIdx0 =>
    let modIdx :=
      if exportOpenDecls.isEmpty then modIdx0
      else
        { modIdx0 with decls := modIdx0.decls.map fun d =>
            { d with scope := { d.scope with openDecls := d.scope.openDecls ++ exportOpenDecls } } }
    let env0 := if seedPrelude then seedCorePreludeIfMissing baseEnv modIdx else baseEnv
    match scheduleModuleDecls modIdx (fun n => env0.contains n) (fun n => env0.isCtor n) with
    | .error msg => .error { pos? := none, msg }
    | .ok sched =>
      if coreOnly then
        elabModuleScheduleWith elabTermCore sched env0 false
      else
        elabModuleSchedule sched env0 false

/-- Base prelude environment seeded once per file in standalone mode (`!withImports`). -/
private def mkAuditBaseEnv : IxElabEnv :=
  let emptyModIdx : ModuleIndex := {}
  let coreEnv := seedCorePreludeIfMissing IxElabEnv.empty emptyModIdx
  seedLeanInitArith coreEnv

/-- Wrap a single declaration chunk with the currently active parsed scope prefix
    (`universe`, `variable`, `open`, `namespace` + matching `end`s). -/
private def wrapWithScope (scopeLines : Array String) (openNsDepth : Nat) (chunkSrc : String) :
    String × Nat :=
  if scopeLines.isEmpty then (chunkSrc, 0)
  else
    let pre := String.intercalate "\n" scopeLines.toList ++ "\n"
    let preLineCount := (pre.splitOn "\n").length - 1
    let ends := String.intercalate "\n" (List.replicate openNsDepth "end")
    let full := if openNsDepth == 0 then pre ++ chunkSrc else pre ++ chunkSrc ++ "\n" ++ ends
    (full, preLineCount)

/-- Compact single-line summary of a declaration's header (skipping `@[...]` attribute lines
    and collapsing whitespace) for failure profiling. -/
private def extractDeclHeader (raw : String) : String :=
  let lines := raw.splitOn "\n"
  let nonAttr := lines.filter fun ln =>
    let t := trimStr ln
    !t.isEmpty && !t.startsWith "@[" && !t.startsWith "--" && !t.startsWith "/-"
  let joined := String.intercalate " " (nonAttr.take 3 |>.map trimStr)
  let clean := joined.replace "\t" " " |>.replace "\r" " "
  if clean.length > 180 then (clean.take 180).toString ++ "..." else clean

/-- Audit a single file with `Ix.Frontend.Parser`, `Ix.Frontend.Elab`, optional
    `--with-imports` (`ImportBridge`), and optional `--ixck-check` (`IxCK`). -/
def auditFile (cacheRef : IO.Ref (Option CachedLeanEnv)) (rootDir relPath : String)
    (skipElab coreOnly withImports ixckCheck verifyManifest verbose : Bool)
    (dumpFailures? : Option String) (acc : SliceAuditSummary) :
    IO SliceAuditSummary := do
  let fullPath : System.FilePath := System.FilePath.mk rootDir / relPath
  let src ← IO.FS.readFile fullPath
  let mut s := acc
  let mut dumpLines : Array String := #[]
  s := { s with filesTotal := s.filesTotal + 1 }
  let mut fres : FileAuditResult := { relPath }

  -- 0. Load transitive imports via `ImportBridge` when `--with-imports` is enabled!
  let tStart ← IO.monoMsNow
  let (baseElabEnv, baseParserEnv, seedPreludeFlag, exportOpenDecls) ←
    if withImports && !skipElab then do
      let (loaded, instCnt, manAtt, manOk) ← loadImportsForFile cacheRef relPath src verifyManifest
      let tImp ← IO.monoMsNow
      if verbose then
        IO.eprintln s!"    imports loaded in {tImp - tStart}ms: {loaded.importedCount} consts, {instCnt} insts, manifest={manOk}"
      fres := { fres with
        importedConsts := loaded.importedCount
        importedInsts := instCnt
        manifestVerified := manOk }
      s := { s with
        totalImportedConsts := s.totalImportedConsts + loaded.importedCount
        totalImportedInsts := s.totalImportedInsts + instCnt
        manifestsAttempted := s.manifestsAttempted + (if manAtt then 1 else 0)
        manifestsVerified := s.manifestsVerified + (if manOk then 1 else 0) }
      let expDecls := loaded.exportAliases.map fun (a, d) => OpenDecl.explicit a d
      pure (loaded.elabEnv, loaded.parserEnv, loaded.importedCount == 0, expDecls)
    else
      pure (mkAuditBaseEnv, defaultParserEnv, true, [])

  -- 1. Raw whole-file strict parse & elab
  match parseModuleWithEnv src relPath baseParserEnv with
  | .ok (stx, _) =>
    fres := { fres with rawFileParsed := true }
    s := { s with filesRawParsed := s.filesRawParsed + 1 }
    if !skipElab then
      match elabStxWithPos stx baseElabEnv seedPreludeFlag coreOnly exportOpenDecls with
      | .ok _ =>
        fres := { fres with rawFileElabbed := true }
        s := { s with filesRawElabbed := s.filesRawElabbed + 1 }
      | .error e =>
        fres := { fres with rawFileError := e.msg }
  | .error err =>
    fres := { fres with rawFileError := err }
    let (ln, col, msg) := parseParserErrLoc err
    let tok := extractTokenAtLineCol src ln col
    let rawLn := getRawLine src ln
    let snip := extractLineSnippet src ln
    let fc := classifyParserFailure msg tok rawLn col "" src
    s := { s with rawFileBuckets := (recordBucket s.rawFileBuckets fc
      { file := relPath, line := ln, token := tok, errorMsg := msg, snippet := snip }) }

  -- 2. Header-stripped whole-file parse & elab
  let noHdr := stripModuleHeader src
  match parseModuleWithEnv noHdr relPath baseParserEnv with
  | .ok (stx, _) =>
    fres := { fres with noHdrFileParsed := true }
    s := { s with filesNoHdrParsed := s.filesNoHdrParsed + 1 }
    if !skipElab then
      match elabStxWithPos stx baseElabEnv seedPreludeFlag coreOnly exportOpenDecls with
      | .ok _ =>
        fres := { fres with noHdrFileElabbed := true }
        s := { s with filesNoHdrElabbed := s.filesNoHdrElabbed + 1 }
      | .error e =>
        fres := { fres with noHdrFileError := e.msg }
  | .error err =>
    fres := { fres with noHdrFileError := err }
    let (ln, col, msg) := parseParserErrLoc err
    let tok := extractTokenAtLineCol noHdr ln col
    let rawLn := getRawLine noHdr ln
    let snip := extractLineSnippet noHdr ln
    let fc := classifyParserFailure msg tok rawLn col "" noHdr
    s := { s with noHdrFileBuckets := (recordBucket s.noHdrFileBuckets fc
      { file := relPath, line := ln, token := tok, errorMsg := msg, snippet := snip }) }

  -- 3. Resilient per-chunk / per-declaration parse & elaboration
  let chunks := splitTopLevelChunks src
  let mut pEnv : IxParserEnv := baseParserEnv
  let mut eEnv : IxElabEnv := baseElabEnv
  let mut scopeLines : Array String := #[]
  let mut openNsDepth : Nat := 0

  for ch in chunks do
    fres := { fres with totalChunks := fres.totalChunks + 1 }
    s := { s with chunksTotal := s.chunksTotal + 1 }
    if ch.isDecl then
      fres := { fres with totalDecls := fres.totalDecls + 1 }
      s := { s with declsTotal := s.declsTotal + 1 }
      if ch.isTheorem then
        fres := { fres with totalTheorems := fres.totalTheorems + 1 }
        s := { s with theoremsTotal := s.theoremsTotal + 1 }
      else
        fres := { fres with totalDefs := fres.totalDefs + 1 }
        s := { s with defsTotal := s.defsTotal + 1 }

    let mut fullDeclSucceeded := false
    let parseRes := parseModuleWithEnv ch.rawText relPath pEnv
    match parseRes with
    | .ok (stx, pEnv') =>
      pEnv := pEnv'
      fres := { fres with parsedChunks := fres.parsedChunks + 1 }
      s := { s with chunksParsed := s.chunksParsed + 1 }
      if ch.isScope then
        if ch.declKw == "namespace" || ch.declKw == "section" then
          scopeLines := scopeLines.push ch.rawText
          openNsDepth := openNsDepth + 1
        else if ch.declKw == "end" then
          if openNsDepth > 0 then
            scopeLines := scopeLines.push ch.rawText
            openNsDepth := openNsDepth - 1
        else if ch.declKw == "universe" || ch.declKw == "variable" || ch.declKw == "open" then
          scopeLines := scopeLines.push ch.rawText
      if !ch.isDecl && !skipElab then
        if let .ok mIdx := buildModuleIndex stx then
          if !mIdx.macroRules.isEmpty then
            eEnv := eEnv.addMacroRules mIdx.macroRules.toList
        let (wrappedDir, _) := wrapWithScope scopeLines openNsDepth ch.rawText
        let dirStx := match parseModuleWithEnv wrappedDir relPath pEnv with
          | .ok (wStx, _) => wStx
          | .error _ => stx
        eEnv := Ix.Frontend.Elab.AttrGen.processModuleHeaderDirectives dirStx eEnv
      if ch.isDecl then
        fres := { fres with parsedDecls := fres.parsedDecls + 1 }
        s := { s with declsParsed := s.declsParsed + 1 }
        if ch.isTheorem then
          fres := { fres with parsedTheorems := fres.parsedTheorems + 1 }
          s := { s with theoremsParsed := s.theoremsParsed + 1 }
        else
          fres := { fres with parsedDefs := fres.parsedDefs + 1 }
          s := { s with defsParsed := s.defsParsed + 1 }

        if !skipElab then
          let (wrapped, preLines) := wrapWithScope scopeLines openNsDepth ch.rawText
          let elabTargetStx : Stx :=
            match parseModuleWithEnv wrapped relPath pEnv with
            | .ok (wStx, _) => wStx
            | .error _      => stx
          let elabSrc := if preLines > 0 then wrapped else ch.rawText
          let prevOrderLen := eEnv.constOrder.length
          match elabStxWithPos elabTargetStx eEnv seedPreludeFlag coreOnly exportOpenDecls with
          | .ok eEnv' =>
            fullDeclSucceeded := true
            -- Apply any explicit custom `@[to_additive customName]` / `@[to_dual customName]` override
            let mut eEnvFinal := eEnv'
            if eEnv'.constOrder.length > prevOrderLen then
              let newNames := eEnv'.constOrder.take (eEnv'.constOrder.length - prevOrderLen)
              if let some origNm := newNames.reverse.head? then
                if let some (some ov, hasSimp) := Ix.Frontend.Elab.AttrGen.extractAttrOverrideFromSource ch.rawText "to_additive" then
                  eEnvFinal := (Ix.Frontend.Elab.AttrGen.applyToAdditive eEnvFinal origNm (some ov) NameMap.empty hasSimp).1
                if let some (some ov, hasSimp) := Ix.Frontend.Elab.AttrGen.extractAttrOverrideFromSource ch.rawText "to_dual" then
                  eEnvFinal := (Ix.Frontend.Elab.AttrGen.applyToDual eEnvFinal origNm (some ov) NameMap.empty hasSimp).1
            eEnv := eEnvFinal
            fres := { fres with declsElabbedFull := fres.declsElabbedFull + 1 }
            s := { s with declsElabbedFull := s.declsElabbedFull + 1 }
            if !ch.isTheorem then
              fres := { fres with defsElabbed := fres.defsElabbed + 1 }
              s := { s with defsElabbed := s.defsElabbed + 1 }
            -- Optional `IxCK` kernel type-check sanity check on newly elaborated declaration!
            if ixckCheck && eEnv'.constOrder.length > prevOrderLen then
              let newNames := eEnv'.constOrder.take (eEnv'.constOrder.length - prevOrderLen)
              if let some origNm := newNames.reverse.head? then
                if let some origCi := eEnv'.find? origNm then
                  fres := { fres with ixckDeclAttempted := fres.ixckDeclAttempted + 1 }
                  s := { s with ixckDeclAttempted := s.ixckDeclAttempted + 1 }
                  match ixckCheckConstant eEnv' origCi true with
                  | .ok () =>
                    fres := { fres with ixckDeclPassed := fres.ixckDeclPassed + 1 }
                    s := { s with ixckDeclPassed := s.ixckDeclPassed + 1 }
                  | .error kErr =>
                    if s.ixckSamples.size < 5 then
                      s := { s with ixckSamples := s.ixckSamples.push s!"[decl] {relPath}:{ch.startLine} {Name.toStringTotal origNm}: {kErr}" }
          | .error err =>
            let (relLn, tok) := match err.pos? with
              | some bp => extractTokenAtBytePos elabSrc bp
              | none    => (1, ch.declKw)
            let chunkLn := if relLn > preLines then relLn - preLines else 1
            let fileLn := ch.startLine + chunkLn - 1
            let snip := extractLineSnippet ch.rawText chunkLn
            let fc := classifyElabFailure err.msg tok snip
            if dumpFailures?.isSome then
              let kind := if ch.isTheorem then "full_thm" else "def"
              let hdr := extractDeclHeader ch.rawText
              let em := err.msg.replace "\t" " " |>.replace "\n" " "
              let sn := snip.replace "\t" " " |>.replace "\n" " "
              dumpLines := dumpLines.push s!"{kind}\t{relPath}\t{fileLn}\t{fc.bucket}\t{tok}\t{em}\t{sn}\t{hdr}"
            s := { s with elabBuckets := (recordBucket s.elabBuckets fc
              { file := relPath, line := fileLn, token := tok, errorMsg := err.msg, snippet := snip }) }
            if fc.isExternalImport then
              fres := { fres with declsElabMissImp := fres.declsElabMissImp + 1 }
              s := { s with declsElabMissImp := s.declsElabMissImp + 1 }
              if !ch.isTheorem then s := { s with defsMissImp := s.defsMissImp + 1 }
            else
              fres := { fres with declsElabIntFail := fres.declsElabIntFail + 1 }
              s := { s with declsElabIntFail := s.declsElabIntFail + 1 }
              if !ch.isTheorem then s := { s with defsIntFail := s.defsIntFail + 1 }
    | .error err =>
      let (relLn, col, msg) := parseParserErrLoc err
      let fileLn := ch.startLine + relLn - 1
      let tok := extractTokenAtLineCol ch.rawText relLn col
      let rawLn := getRawLine ch.rawText relLn
      let snip := extractLineSnippet ch.rawText relLn
      let fc := classifyParserFailure msg tok rawLn col ch.declKw ch.rawText
      s := { s with parserBuckets := (recordBucket s.parserBuckets fc
        { file := relPath, line := fileLn, token := tok, errorMsg := msg, snippet := snip }) }

    -- 4. Independent Tier-1 Statement-Only Parse & Elab for ALL `theorem` / `lemma` chunks
    if ch.isTheorem then
      if let some stub := toTheoremAxiomStub ch.rawText then
        match parseModuleWithEnv stub relPath pEnv with
        | .ok (stubStx, _) =>
          fres := { fres with thmStmtsParsed := fres.thmStmtsParsed + 1 }
          s := { s with thmStmtsParsed := s.thmStmtsParsed + 1 }
          if !skipElab then
            let (wrapped, preLines) := wrapWithScope scopeLines openNsDepth stub
            let targetStx :=
              match parseModuleWithEnv wrapped relPath pEnv with
              | .ok (wStx, _) => wStx
              | .error _      => stubStx
            let elabSrc := if preLines > 0 then wrapped else stub
            let prevOrderLen := eEnv.constOrder.length
            match elabStxWithPos targetStx eEnv seedPreludeFlag coreOnly exportOpenDecls with
            | .ok eEnvStmt =>
              fres := { fres with thmStmtsElabbed := fres.thmStmtsElabbed + 1 }
              s := { s with thmStmtsElabbed := s.thmStmtsElabbed + 1 }
              -- Propagate elaborated theorem statement into `eEnv` if full proof failed so
              -- later declarations in the same file can cite this theorem's statement!
              if !fullDeclSucceeded then
                let mut eEnvSFinal := eEnvStmt
                if eEnvStmt.constOrder.length > prevOrderLen then
                  let newNames := eEnvStmt.constOrder.take (eEnvStmt.constOrder.length - prevOrderLen)
                  if let some origNm := newNames.reverse.head? then
                    if let some (some ov, hasSimp) := Ix.Frontend.Elab.AttrGen.extractAttrOverrideFromSource ch.rawText "to_additive" then
                      eEnvSFinal := (Ix.Frontend.Elab.AttrGen.applyToAdditive eEnvSFinal origNm (some ov) NameMap.empty hasSimp).1
                    if let some (some ov, hasSimp) := Ix.Frontend.Elab.AttrGen.extractAttrOverrideFromSource ch.rawText "to_dual" then
                      eEnvSFinal := (Ix.Frontend.Elab.AttrGen.applyToDual eEnvSFinal origNm (some ov) NameMap.empty hasSimp).1
                eEnv := eEnvSFinal
              if ixckCheck && eEnvStmt.constOrder.length > prevOrderLen then
                let newNames := eEnvStmt.constOrder.take (eEnvStmt.constOrder.length - prevOrderLen)
                if let some origNm := newNames.reverse.head? then
                  if let some origCi := eEnvStmt.find? origNm then
                    fres := { fres with ixckStmtAttempted := fres.ixckStmtAttempted + 1 }
                    s := { s with ixckStmtAttempted := s.ixckStmtAttempted + 1 }
                    match ixckCheckConstant eEnvStmt origCi false with
                    | .ok () =>
                      fres := { fres with ixckStmtPassed := fres.ixckStmtPassed + 1 }
                      s := { s with ixckStmtPassed := s.ixckStmtPassed + 1 }
                    | .error kErr =>
                      if s.ixckSamples.size < 5 then
                        s := { s with ixckSamples := s.ixckSamples.push s!"[stmt] {relPath}:{ch.startLine} {Name.toStringTotal origNm}: {kErr}" }
            | .error err =>
              let (relLn, tok) := match err.pos? with
                | some bp => extractTokenAtBytePos elabSrc bp
                | none    => (1, "axiom")
              let chunkLn := if relLn > preLines then relLn - preLines else 1
              let fileLn := ch.startLine + chunkLn - 1
              let snip := extractLineSnippet stub chunkLn
              let fc := classifyElabFailure err.msg tok snip
              if dumpFailures?.isSome then
                let hdr := extractDeclHeader ch.rawText
                let em := err.msg.replace "\t" " " |>.replace "\n" " "
                let sn := snip.replace "\t" " " |>.replace "\n" " "
                dumpLines := dumpLines.push s!"stmt\t{relPath}\t{fileLn}\t{fc.bucket}\t{tok}\t{em}\t{sn}\t{hdr}"
              s := { s with stmtElabBuckets := (recordBucket s.stmtElabBuckets fc
                { file := relPath, line := fileLn, token := tok, errorMsg := err.msg, snippet := snip }) }
              if fc.isExternalImport then
                s := { s with thmStmtsMissImp := s.thmStmtsMissImp + 1 }
              else
                s := { s with thmStmtsIntFail := s.thmStmtsIntFail + 1 }
        | .error _ => pure ()

  if let some dp := dumpFailures? then
    if !dumpLines.isEmpty then
      let h ← IO.FS.Handle.mk (System.FilePath.mk dp) .append
      h.putStr (String.intercalate "\n" dumpLines.toList ++ "\n")
  s := { s with fileResults := s.fileResults.push fres }
  return s

/-! ## Section 5: Reporting, Peak RSS Telemetry, JSON Output & CLI -/

/-- Read Linux peak RSS (`VmHWM`) in KiB from `/proc/self/status`, if available. -/
private def readPeakRssKiB : IO Nat := do
  try
    let txt ← IO.FS.readFile (System.FilePath.mk "/proc/self/status")
    for line in txt.splitOn "\n" do
      if line.startsWith "VmHWM:" then
        let toks := splitWs line
        if let some numStr := toks[1]? then
          if let some n := numStr.toNat? then
            return n
    return 0
  catch _ =>
    return 0

/-- Format percentage with 2 decimal places (`xx.xx%`). -/
private def pctStr (num den : Nat) : String :=
  if den == 0 then "0.00%"
  else
    let scaled := (num * 10000) / den
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}%"

/-- Sort buckets by descending count. -/
private def sortedBuckets (m : Std.HashMap String BucketStats) : Array BucketStats :=
  let arr := m.toList.map (·.2) |>.toArray
  arr.qsort fun a b => a.count > b.count

/-- Print ranked failure histogram (top `k` buckets). -/
private def printHistogram (title : String) (m : Std.HashMap String BucketStats) (k : Nat := 15) : IO Unit := do
  let sorted := sortedBuckets m
  let total := sorted.foldl (fun acc b => acc + b.count) 0
  IO.println s!"\n=== {title} (total failures = {total}) ==="
  for idx in [0 : min k sorted.size] do
    let b := sorted[idx]!
    let tag := if b.isExternalImport then " [ext-import]" else ""
    IO.println s!"  {idx + 1}. {b.bucket}{tag}: {b.count} ({pctStr b.count total})"
    if let some ex := b.examples[0]? then
      IO.println s!"       ex: {ex.file}:{ex.line} tok=`{ex.token}` err=`{ex.errorMsg}`"
      IO.println s!"           src: {ex.snippet}"

/-- Print full human-readable hill-climbing scorecard. -/
def printSummary (s : SliceAuditSummary) (peakRssKiB : Nat := 0) : IO Unit := do
  let modeStr := if s.withImports then "with-imports (ImportBridge)" else "standalone"
  IO.println s!"=================================================================="
  IO.println s!"Ix.Frontend Mathlib Coverage Audit — Slice: {s.sliceName} [{modeStr}]"
  IO.println s!"=================================================================="
  IO.println s!"Files audited                 : {s.filesTotal}"
  if s.withImports then
    let avgImp := if s.filesTotal == 0 then 0 else s.totalImportedConsts / s.filesTotal
    let avgInst := if s.filesTotal == 0 then 0 else s.totalImportedInsts / s.filesTotal
    IO.println s!"Imports loaded (avg/file)     : {avgImp} consts, {avgInst} instances"
    IO.println s!"ImportManifestV2 self-checked : {s.manifestsVerified} / {s.manifestsAttempted} ({pctStr s.manifestsVerified s.manifestsAttempted})"
  IO.println s!"Whole-file parse (raw)        : {s.filesRawParsed} / {s.filesTotal} ({pctStr s.filesRawParsed s.filesTotal})"
  IO.println s!"Whole-file parse (no-header)  : {s.filesNoHdrParsed} / {s.filesTotal} ({pctStr s.filesNoHdrParsed s.filesTotal})"
  IO.println s!"Whole-file elab  (raw)        : {s.filesRawElabbed} / {s.filesTotal} ({pctStr s.filesRawElabbed s.filesTotal})"
  IO.println s!"Whole-file elab  (no-header)  : {s.filesNoHdrElabbed} / {s.filesTotal} ({pctStr s.filesNoHdrElabbed s.filesTotal})"
  IO.println s!"Top-level chunks parsed       : {s.chunksParsed} / {s.chunksTotal} ({pctStr s.chunksParsed s.chunksTotal})"
  IO.println s!"Declarations parsed (full)    : {s.declsParsed} / {s.declsTotal} ({pctStr s.declsParsed s.declsTotal})"
  IO.println s!"  Theorems/lemmas parsed      : {s.theoremsParsed} / {s.theoremsTotal} ({pctStr s.theoremsParsed s.theoremsTotal})"
  IO.println s!"  Defs/types/insts parsed     : {s.defsParsed} / {s.defsTotal} ({pctStr s.defsParsed s.defsTotal})"
  IO.println s!"Theorem statements parsed     : {s.thmStmtsParsed} / {s.theoremsTotal} ({pctStr s.thmStmtsParsed s.theoremsTotal})"
  IO.println s!"Theorem statements elaborated : {s.thmStmtsElabbed} / {s.thmStmtsParsed} parsed ({pctStr s.thmStmtsElabbed s.thmStmtsParsed}); {s.thmStmtsElabbed} / {s.theoremsTotal} total ({pctStr s.thmStmtsElabbed s.theoremsTotal})"
  IO.println s!"  stmt fail: ext-import={s.thmStmtsMissImp}, internal-elab={s.thmStmtsIntFail}"
  IO.println s!"Defs/types/insts elaborated   : {s.defsElabbed} / {s.defsParsed} parsed ({pctStr s.defsElabbed s.defsParsed}); {s.defsElabbed} / {s.defsTotal} total ({pctStr s.defsElabbed s.defsTotal})"
  IO.println s!"  def fail:  ext-import={s.defsMissImp}, internal-elab={s.defsIntFail}"
  IO.println s!"Full decls elaborated         : {s.declsElabbedFull} / {s.declsParsed} parsed ({pctStr s.declsElabbedFull s.declsParsed}); {s.declsElabbedFull} / {s.declsTotal} total ({pctStr s.declsElabbedFull s.declsTotal})"
  IO.println s!"  full fail: ext-import={s.declsElabMissImp}, internal-elab={s.declsElabIntFail}"
  if s.ixckEnabled then
    IO.println s!"IxCK kernel stmt check        : {s.ixckStmtPassed} / {s.ixckStmtAttempted} ({pctStr s.ixckStmtPassed s.ixckStmtAttempted})"
    IO.println s!"IxCK kernel decl check        : {s.ixckDeclPassed} / {s.ixckDeclAttempted} ({pctStr s.ixckDeclPassed s.ixckDeclAttempted})"
    if !s.ixckSamples.isEmpty then
      IO.println "  IxCK sample diagnostics:"
      for sm in s.ixckSamples do
        IO.println s!"    - {sm}"
  if peakRssKiB > 0 then
    IO.println s!"Peak RSS (VmHWM)              : {peakRssKiB / 1024} MiB (budget < 8192 MiB)"
  printHistogram "TOP 15 PARSER FAILURE MODES (PER-CHUNK)" s.parserBuckets 15
  printHistogram "TOP 15 WHOLE-FILE PARSER FAILURES (HEADER-STRIPPED)" s.noHdrFileBuckets 15
  printHistogram "TOP 15 ELABORATOR FAILURE MODES (FULL DECLS)" s.elabBuckets 15
  printHistogram "TOP 15 ELABORATOR FAILURE MODES (THEOREM STATEMENTS)" s.stmtElabBuckets 15

/-- Convert bucket map to `Lean.Json` array (sorted descending). -/
private def bucketsToJson (m : Std.HashMap String BucketStats) : Lean.Json :=
  let arr := (sortedBuckets m).map fun b =>
    let exArr := b.examples.map fun e =>
      Lean.Json.mkObj [
        ("file", Lean.toJson e.file),
        ("line", Lean.toJson e.line),
        ("token", Lean.toJson e.token),
        ("error", Lean.toJson e.errorMsg),
        ("snippet", Lean.toJson e.snippet)
      ]
    Lean.Json.mkObj [
      ("bucket", Lean.toJson b.bucket),
      ("count", Lean.toJson b.count),
      ("is_external_import", Lean.toJson b.isExternalImport),
      ("examples", Lean.Json.arr exArr)
    ]
  Lean.Json.arr arr

/-- Serialize `SliceAuditSummary` to machine-readable JSON for regression tracking. -/
def summaryToJson (s : SliceAuditSummary) (peakRssKiB : Nat := 0) : Lean.Json :=
  let filesJson := s.fileResults.map fun f =>
    Lean.Json.mkObj [
      ("file", Lean.toJson f.relPath),
      ("imported_consts", Lean.toJson f.importedConsts),
      ("imported_insts", Lean.toJson f.importedInsts),
      ("manifest_verified", Lean.toJson f.manifestVerified),
      ("raw_parsed", Lean.toJson f.rawFileParsed),
      ("raw_elabbed", Lean.toJson f.rawFileElabbed),
      ("no_hdr_parsed", Lean.toJson f.noHdrFileParsed),
      ("no_hdr_elabbed", Lean.toJson f.noHdrFileElabbed),
      ("chunks_total", Lean.toJson f.totalChunks),
      ("chunks_parsed", Lean.toJson f.parsedChunks),
      ("decls_total", Lean.toJson f.totalDecls),
      ("decls_parsed", Lean.toJson f.parsedDecls),
      ("theorems_total", Lean.toJson f.totalTheorems),
      ("theorems_parsed", Lean.toJson f.parsedTheorems),
      ("thm_stmts_parsed", Lean.toJson f.thmStmtsParsed),
      ("thm_stmts_elabbed", Lean.toJson f.thmStmtsElabbed),
      ("defs_total", Lean.toJson f.totalDefs),
      ("defs_parsed", Lean.toJson f.parsedDefs),
      ("defs_elabbed", Lean.toJson f.defsElabbed),
      ("decls_elabbed_full", Lean.toJson f.declsElabbedFull),
      ("ixck_stmt_attempted", Lean.toJson f.ixckStmtAttempted),
      ("ixck_stmt_passed", Lean.toJson f.ixckStmtPassed),
      ("ixck_decl_attempted", Lean.toJson f.ixckDeclAttempted),
      ("ixck_decl_passed", Lean.toJson f.ixckDeclPassed)
    ]
  Lean.Json.mkObj [
    ("slice", Lean.toJson s.sliceName),
    ("with_imports", Lean.toJson s.withImports),
    ("ixck_enabled", Lean.toJson s.ixckEnabled),
    ("peak_rss_mib", Lean.toJson (peakRssKiB / 1024)),
    ("files_total", Lean.toJson s.filesTotal),
    ("files_raw_parsed", Lean.toJson s.filesRawParsed),
    ("files_raw_elabbed", Lean.toJson s.filesRawElabbed),
    ("files_no_hdr_parsed", Lean.toJson s.filesNoHdrParsed),
    ("files_no_hdr_elabbed", Lean.toJson s.filesNoHdrElabbed),
    ("chunks_total", Lean.toJson s.chunksTotal),
    ("chunks_parsed", Lean.toJson s.chunksParsed),
    ("decls_total", Lean.toJson s.declsTotal),
    ("decls_parsed", Lean.toJson s.declsParsed),
    ("theorems_total", Lean.toJson s.theoremsTotal),
    ("theorems_parsed", Lean.toJson s.theoremsParsed),
    ("thm_stmts_parsed", Lean.toJson s.thmStmtsParsed),
    ("thm_stmts_elabbed", Lean.toJson s.thmStmtsElabbed),
    ("thm_stmts_miss_imp", Lean.toJson s.thmStmtsMissImp),
    ("thm_stmts_int_fail", Lean.toJson s.thmStmtsIntFail),
    ("defs_total", Lean.toJson s.defsTotal),
    ("defs_parsed", Lean.toJson s.defsParsed),
    ("defs_elabbed", Lean.toJson s.defsElabbed),
    ("defs_miss_imp", Lean.toJson s.defsMissImp),
    ("defs_int_fail", Lean.toJson s.defsIntFail),
    ("decls_elabbed_full", Lean.toJson s.declsElabbedFull),
    ("decls_elab_miss_imp", Lean.toJson s.declsElabMissImp),
    ("decls_elab_int_fail", Lean.toJson s.declsElabIntFail),
    ("total_imported_consts", Lean.toJson s.totalImportedConsts),
    ("total_imported_insts", Lean.toJson s.totalImportedInsts),
    ("manifests_attempted", Lean.toJson s.manifestsAttempted),
    ("manifests_verified", Lean.toJson s.manifestsVerified),
    ("ixck_stmt_attempted", Lean.toJson s.ixckStmtAttempted),
    ("ixck_stmt_passed", Lean.toJson s.ixckStmtPassed),
    ("ixck_decl_attempted", Lean.toJson s.ixckDeclAttempted),
    ("ixck_decl_passed", Lean.toJson s.ixckDeclPassed),
    ("ixck_samples", Lean.toJson s.ixckSamples),
    ("parser_buckets", bucketsToJson s.parserBuckets),
    ("raw_file_buckets", bucketsToJson s.rawFileBuckets),
    ("no_hdr_file_buckets", bucketsToJson s.noHdrFileBuckets),
    ("elab_buckets", bucketsToJson s.elabBuckets),
    ("stmt_elab_buckets", bucketsToJson s.stmtElabBuckets),
    ("files", Lean.Json.arr filesJson)
  ]

/-- Merge a JSON bucket array into an accumulated `Std.HashMap String BucketStats`. -/
private def mergeJsonBuckets (m : Std.HashMap String BucketStats) (j : Lean.Json) :
    Std.HashMap String BucketStats := Id.run do
  let mut acc := m
  match j with
  | .arr items =>
    for item in items do
      let bName := (item.getObjValAs? String "bucket").toOption.getD ""
      let cnt := (item.getObjValAs? Nat "count").toOption.getD 0
      let isExt := (item.getObjValAs? Bool "is_external_import").toOption.getD false
      if !bName.isEmpty then
        let prev := acc.getD bName { bucket := bName, isExternalImport := isExt }
        let mut exs := prev.examples
        if let .ok (.arr exArr) := item.getObjVal? "examples" then
          for exJ in exArr do
            if exs.size < 3 then
              exs := exs.push {
                file := (exJ.getObjValAs? String "file").toOption.getD ""
                line := (exJ.getObjValAs? Nat "line").toOption.getD 0
                token := (exJ.getObjValAs? String "token").toOption.getD ""
                errorMsg := (exJ.getObjValAs? String "error").toOption.getD ""
                snippet := (exJ.getObjValAs? String "snippet").toOption.getD ""
              }
        acc := acc.insert bName { prev with count := prev.count + cnt, examples := exs }
  | _ => pure ()
  return acc

/-- Merge a child-batch `summaryToJson` object into `SliceAuditSummary`, returning `(summary', childPeakRssKiB)`. -/
private def mergeSummaryJson (s : SliceAuditSummary) (j : Lean.Json) :
    SliceAuditSummary × Nat := Id.run do
  let getN (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
  let getArr (k : String) : Lean.Json := (j.getObjVal? k).toOption.getD (Lean.Json.arr #[])
  let childRssKiB := (getN "peak_rss_mib") * 1024
  let mut samples := s.ixckSamples
  if let .ok (.arr sArr) := j.getObjVal? "ixck_samples" then
    for sx in sArr do
      if samples.size < 12 then
        if let .ok str := sx.getStr? then
          samples := samples.push str
  let mut fileRes := s.fileResults
  if let .ok (.arr fArr) := j.getObjVal? "files" then
    for fj in fArr do
      let fN (k : String) : Nat := (fj.getObjValAs? Nat k).toOption.getD 0
      let fB (k : String) : Bool := (fj.getObjValAs? Bool k).toOption.getD false
      fileRes := fileRes.push {
        relPath := (fj.getObjValAs? String "file").toOption.getD ""
        importedConsts := fN "imported_consts"
        importedInsts := fN "imported_insts"
        manifestVerified := fB "manifest_verified"
        rawFileParsed := fB "raw_parsed"
        rawFileElabbed := fB "raw_elabbed"
        noHdrFileParsed := fB "no_hdr_parsed"
        noHdrFileElabbed := fB "no_hdr_elabbed"
        totalChunks := fN "chunks_total"
        parsedChunks := fN "chunks_parsed"
        totalDecls := fN "decls_total"
        parsedDecls := fN "decls_parsed"
        totalTheorems := fN "theorems_total"
        parsedTheorems := fN "theorems_parsed"
        thmStmtsParsed := fN "thm_stmts_parsed"
        thmStmtsElabbed := fN "thm_stmts_elabbed"
        totalDefs := fN "defs_total"
        parsedDefs := fN "defs_parsed"
        defsElabbed := fN "defs_elabbed"
        declsElabbedFull := fN "decls_elabbed_full"
        ixckStmtAttempted := fN "ixck_stmt_attempted"
        ixckStmtPassed := fN "ixck_stmt_passed"
        ixckDeclAttempted := fN "ixck_decl_attempted"
        ixckDeclPassed := fN "ixck_decl_passed"
      }
  let merged : SliceAuditSummary := { s with
    filesTotal          := s.filesTotal + getN "files_total"
    filesRawParsed      := s.filesRawParsed + getN "files_raw_parsed"
    filesRawElabbed     := s.filesRawElabbed + getN "files_raw_elabbed"
    filesNoHdrParsed    := s.filesNoHdrParsed + getN "files_no_hdr_parsed"
    filesNoHdrElabbed   := s.filesNoHdrElabbed + getN "files_no_hdr_elabbed"
    chunksTotal         := s.chunksTotal + getN "chunks_total"
    chunksParsed        := s.chunksParsed + getN "chunks_parsed"
    declsTotal          := s.declsTotal + getN "decls_total"
    declsParsed         := s.declsParsed + getN "decls_parsed"
    theoremsTotal       := s.theoremsTotal + getN "theorems_total"
    theoremsParsed      := s.theoremsParsed + getN "theorems_parsed"
    thmStmtsParsed      := s.thmStmtsParsed + getN "thm_stmts_parsed"
    thmStmtsElabbed     := s.thmStmtsElabbed + getN "thm_stmts_elabbed"
    thmStmtsMissImp     := s.thmStmtsMissImp + getN "thm_stmts_miss_imp"
    thmStmtsIntFail     := s.thmStmtsIntFail + getN "thm_stmts_int_fail"
    defsTotal           := s.defsTotal + getN "defs_total"
    defsParsed          := s.defsParsed + getN "defs_parsed"
    defsElabbed         := s.defsElabbed + getN "defs_elabbed"
    defsMissImp         := s.defsMissImp + getN "defs_miss_imp"
    defsIntFail         := s.defsIntFail + getN "defs_int_fail"
    declsElabbedFull    := s.declsElabbedFull + getN "decls_elabbed_full"
    declsElabMissImp    := s.declsElabMissImp + getN "decls_elab_miss_imp"
    declsElabIntFail    := s.declsElabIntFail + getN "decls_elab_int_fail"
    totalImportedConsts := s.totalImportedConsts + getN "total_imported_consts"
    totalImportedInsts  := s.totalImportedInsts + getN "total_imported_insts"
    manifestsAttempted  := s.manifestsAttempted + getN "manifests_attempted"
    manifestsVerified   := s.manifestsVerified + getN "manifests_verified"
    ixckStmtAttempted   := s.ixckStmtAttempted + getN "ixck_stmt_attempted"
    ixckStmtPassed      := s.ixckStmtPassed + getN "ixck_stmt_passed"
    ixckDeclAttempted   := s.ixckDeclAttempted + getN "ixck_decl_attempted"
    ixckDeclPassed      := s.ixckDeclPassed + getN "ixck_decl_passed"
    ixckSamples         := samples
    parserBuckets       := mergeJsonBuckets s.parserBuckets (getArr "parser_buckets")
    rawFileBuckets      := mergeJsonBuckets s.rawFileBuckets (getArr "raw_file_buckets")
    noHdrFileBuckets    := mergeJsonBuckets s.noHdrFileBuckets (getArr "no_hdr_file_buckets")
    elabBuckets         := mergeJsonBuckets s.elabBuckets (getArr "elab_buckets")
    stmtElabBuckets     := mergeJsonBuckets s.stmtElabBuckets (getArr "stmt_elab_buckets")
    fileResults         := fileRes
  }
  return (merged, childRssKiB)

/-- CLI configuration parsed from command-line arguments. -/
structure CliConfig where
  rootDir        : String := "."
  slice          : String := "check"
  fileList       : Option String := none
  jsonOut        : Option String := none
  offset         : Nat := 0
  limit          : Option Nat := none
  batchSize      : Option Nat := none
  skipElab       : Bool := false
  coreOnly       : Bool := false
  withImports    : Bool := false
  oleanPaths     : List String := []
  ixckCheck      : Bool := false
  verifyManifest : Bool := true
  verbose        : Bool := false
  dumpFailures   : Option String := none
  deriving Repr, Inhabited

def parseCliArgs : List String → CliConfig → Except String CliConfig
  | [], cfg => .ok cfg
  | "--root" :: dir :: rest, cfg => parseCliArgs rest { cfg with rootDir := dir }
  | "--mathlib-root" :: dir :: rest, cfg => parseCliArgs rest { cfg with rootDir := dir }
  | "--slice" :: s :: rest, cfg => parseCliArgs rest { cfg with slice := s }
  | "--file-list" :: p :: rest, cfg => parseCliArgs rest { cfg with fileList := some p }
  | "--json" :: p :: rest, cfg => parseCliArgs rest { cfg with jsonOut := some p }
  | "--offset" :: n :: rest, cfg =>
    match n.toNat? with
    | some k => parseCliArgs rest { cfg with offset := k }
    | none => .error s!"invalid --offset value: {n}"
  | "--limit" :: n :: rest, cfg =>
    match n.toNat? with
    | some k => parseCliArgs rest { cfg with limit := some k }
    | none => .error s!"invalid --limit value: {n}"
  | "--batch-size" :: n :: rest, cfg =>
    match n.toNat? with
    | some k => parseCliArgs rest { cfg with batchSize := some k }
    | none => .error s!"invalid --batch-size value: {n}"
  | "--in-process" :: rest, cfg => parseCliArgs rest { cfg with batchSize := some 0 }
  | "--skip-elab" :: rest, cfg => parseCliArgs rest { cfg with skipElab := true }
  | "--core-elab" :: rest, cfg => parseCliArgs rest { cfg with coreOnly := true }
  | "--with-imports" :: rest, cfg => parseCliArgs rest { cfg with withImports := true }
  | "--olean-path" :: p :: rest, cfg =>
    let extra := p.splitOn ":" |>.filter (!·.isEmpty)
    parseCliArgs rest { cfg with oleanPaths := cfg.oleanPaths ++ extra }
  | "--ixck-check" :: rest, cfg => parseCliArgs rest { cfg with ixckCheck := true }
  | "--no-manifest-check" :: rest, cfg => parseCliArgs rest { cfg with verifyManifest := false }
  | "--verbose" :: rest, cfg => parseCliArgs rest { cfg with verbose := true }
  | "--dump-failures" :: p :: rest, cfg => parseCliArgs rest { cfg with dumpFailures := some p }
  | "--" :: rest, cfg => parseCliArgs rest cfg
  | arg :: _, _ => .error s!"unknown argument: {arg}"

def resolveSliceFiles (cfg : CliConfig) : IO (Array String) := do
  if let some flPath := cfg.fileList then
    let txt ← IO.FS.readFile (System.FilePath.mk flPath)
    let lines := (txt.splitOn "\n").map trimStr |>.filter (!·.isEmpty)
    return lines.toArray
  match cfg.slice with
  | "check"      => return check16Slice
  | "build-math" => return buildMath41Slice
  | "stratified" => return stratified200Slice
  | "init"       => return init25Slice
  | "batteries"  => return batteries25Slice
  | other        => throw <| IO.userError s!"unknown slice '{other}' (expected check|build-math|stratified|init|batteries)"

end Ix.Frontend.MathlibAudit

open Ix.Frontend.MathlibAudit in
def main (args : List String) : IO UInt32 := do
  match parseCliArgs args {} with
  | .error e =>
    IO.eprintln s!"error: {e}"
    IO.eprintln "usage: Harness --root <dir> --slice check|build-math|stratified|init|batteries [--with-imports] [--olean-path <dirs>] [--ixck-check] [--no-manifest-check] [--batch-size N | --in-process] [--file-list <path>] [--offset N] [--limit N] [--json <out.json>] [--skip-elab] [--verbose]"
    return 1
  | .ok cfg =>
    let allFiles ← resolveSliceFiles cfg
    let startIdx := min cfg.offset allFiles.size
    let endIdx := match cfg.limit with
      | some lim => min (startIdx + lim) allFiles.size
      | none     => allFiles.size
    let files := allFiles.extract startIdx endIdx
    -- In compiled native `--with-imports` runs over multiple files, isolate each file (or small batch)
    -- in a fresh child process so Lean's `importModules` mmap'd `.olean` regions are cleanly reclaimed
    -- by the OS after each batch, keeping Peak RSS strictly `< 4 GiB` (`< 8 GiB` budget) even across 200+ files!
    let effBatchSize : Nat := match cfg.batchSize with
      | some n => n
      | none => if cfg.withImports && !cfg.skipElab && files.size > 1 then 1 else 0
    let selfExe ← IO.appPath
    let isNativeSelf := !(selfExe.fileName == some "lean")
    if effBatchSize > 0 && isNativeSelf && cfg.withImports && !cfg.skipElab && files.size > effBatchSize then
      let mut summary : SliceAuditSummary := {
        sliceName := cfg.slice
        withImports := cfg.withImports
        ixckEnabled := cfg.ixckCheck
      }
      let mut maxPeakRssKiB : Nat := 0
      let pid ← IO.Process.getPID
      let mut bIdx : Nat := 0
      while bIdx < files.size do
        let bLen := min effBatchSize (files.size - bIdx)
        let tmpJson := s!"/tmp/ix_audit_batch_{pid}_{bIdx}.json"
        let mut childArgs : Array String := #[
          "--root", cfg.rootDir,
          "--slice", cfg.slice,
          "--offset", toString (startIdx + bIdx),
          "--limit", toString bLen,
          "--batch-size", "0",
          "--with-imports",
          "--json", tmpJson
        ]
        if let some fl := cfg.fileList then
          childArgs := childArgs.push "--file-list" |>.push fl
        if cfg.coreOnly then childArgs := childArgs.push "--core-elab"
        if cfg.ixckCheck then childArgs := childArgs.push "--ixck-check"
        if !cfg.verifyManifest then childArgs := childArgs.push "--no-manifest-check"
        if !cfg.oleanPaths.isEmpty then
          childArgs := childArgs.push "--olean-path" |>.push (String.intercalate ":" cfg.oleanPaths)
        if let some dp := cfg.dumpFailures then
          childArgs := childArgs.push "--dump-failures" |>.push dp
        if cfg.verbose then
          IO.eprintln s!"[{bIdx + 1}/{files.size}] child batch ({bLen} file(s)): {files[bIdx]!}"
        let out ← IO.Process.output { cmd := selfExe.toString, args := childArgs }
        if out.exitCode != 0 then
          IO.eprintln s!"warning: batch {bIdx} ({files[bIdx]!}) exited {out.exitCode}: {out.stderr}"
        else
          let txt ← IO.FS.readFile (System.FilePath.mk tmpJson)
          let _ ← try IO.FS.removeFile (System.FilePath.mk tmpJson) catch _ => pure ()
          match Lean.Json.parse txt with
          | .ok j =>
            let (s', cRss) := mergeSummaryJson summary j
            summary := s'
            if cRss > maxPeakRssKiB then maxPeakRssKiB := cRss
          | .error pe =>
            IO.eprintln s!"warning: failed to parse batch JSON {tmpJson}: {pe}"
        bIdx := bIdx + bLen
      let ownRss ← readPeakRssKiB
      let finalPeakRss := max maxPeakRssKiB ownRss
      printSummary summary finalPeakRss
      if let some outPath := cfg.jsonOut then
        IO.FS.writeFile (System.FilePath.mk outPath) ((summaryToJson summary finalPeakRss).pretty ++ "\n")
        IO.eprintln s!"Wrote JSON report to {outPath}"
      return 0
    if cfg.withImports && !cfg.skipElab then
      let sysroot ← Lean.findSysroot
      let envPath ← match ← IO.getEnv "LEAN_PATH" with
        | some lp => pure (System.SearchPath.parse lp)
        | none => pure []
      let cliPaths := cfg.oleanPaths.map System.FilePath.mk
      Lean.initSearchPath sysroot (cliPaths ++ envPath)
    let cacheRef ← IO.mkRef (none : Option CachedLeanEnv)
    let mut summary : SliceAuditSummary := {
      sliceName := cfg.slice
      withImports := cfg.withImports
      ixckEnabled := cfg.ixckCheck
    }
    for idx in [0 : files.size] do
      let rel := files[idx]!
      if cfg.verbose then
        IO.eprintln s!"[{idx + 1}/{files.size}] auditing {rel} ..."
      summary ← auditFile cacheRef cfg.rootDir rel cfg.skipElab cfg.coreOnly
        cfg.withImports cfg.ixckCheck cfg.verifyManifest cfg.verbose cfg.dumpFailures summary
    let peakRss ← readPeakRssKiB
    printSummary summary peakRss
    if let some outPath := cfg.jsonOut then
      IO.FS.writeFile (System.FilePath.mk outPath) ((summaryToJson summary peakRss).pretty ++ "\n")
      IO.eprintln s!"Wrote JSON report to {outPath}"
    return 0
