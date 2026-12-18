/-
  Tests/Ix/Frontend.lean

  Comprehensive test suite for the pure, deterministic Ix frontend (`Ix/Frontend/*`):
  1. Pure parser (`Text -> Ix.Syntax`): commands, terms, operators, `#<hash>`, `map Name := #<hash>`
  2. Substructural `@[...]` mode contracts (`@[unique]`, `@[erased]`, `@[once]`, `@[borrowed]`, `let @[borrow]`)
  3. Order-free & `mutual`-free declarations via Tarjan SCC (`SccPass.lean`)
  4. In-elaborator block & constructor canonicalization (with source-order tie-breaking for α-identical ctors)
  5. Surgery-free `AuxDecls` (`.rec`, `.recOn`, `.casesOn`, `._ctorIdx`, structure projections)
  6. Structural recursion (`recOn`), tactics, and `String`/`Nat` acceleration
  7. Programmable module mapping (`map Name := #<hash>`) & `ElabClaim` verification
  8. Kernel-level `rfl` reductions (`lexer`, `tarjan`, `parseSource`, `buildModuleIndex`, `elabModuleSyntax`)
  9. Fermat's Last Theorem proposition (`flt_pinned` & `FermatLastTheorem`) elaboration (unhinted & hinted)
  10. Advanced frontend (`where`, `let rec`, auto-implicits, `deriving`, `extends`, `@[simp]`, `Coe`, operators)
  11. IxVCS AST & type-aware module merge engine (`mergeSource2`, `mergeSource3`, `#merge`, proof irrelevance)
  12. Wave 1 Mathlib tactics (`calc`, `rcases`, `obtain`, `rintro`, `Iff rw`/`simp`, `suffices`, `subst`, `by_cases`, `by_contra`, `use`)
  13. Wave 2 surface idioms & declarative macros (`∃`, bounded `∀`/`∃`, `dite`, `·`, nested `⟨...⟩`, spread, `notation`, `macro_rules`)
  14. Wave 3 decision procedures (`norm_num`, `ring`, `omega`) & tactic `ElabHints` verification
  15. Tracks A-C (`Format` round-trip, multi-module DAG & `.ixe` hydration, certified compiler bridge)
  16. N-3: Arbitrary-precision 256-bit BN254 hex & binary literals + `Sym.ofNat` exact fidelity
  17. CorePure & monadic soundness: unassigned `.mvar` refusal (`theorem bogus : False := by done`, `:= _`, etc.)
  18. CorePure & monadic safety modifiers: `unsafe`/`partial` preservation & invalid-modifier refusal
  19. E3: Canonical wire codec (`encodeVarNat`/`decodeVarNat`, overlong LEB128 refusal, strict UTF-8 refusal, `DataValue.ofSyntax`, injectivity proofs)
  20. E7: Canonical hash unification (`hashSyntax` & `hashIxonEnv` matching `AssumptionTree.root`)
  21. E2: Fail-closed circuit entrypoints (`verifyParseWith`, `verifyElabWith`, `verifyElabStxWith`) & `verifyElabClaimPure`
  22. CorePure-vs-monadic agreement on `hashAlphaEnvHost` & `hashExportsHost`
  23. E12-lite first-order `Ix.ConstantInfo -> Ixon.Constant` v5 serializer, `AssumptionTree` root, & `ElabCmd`
  23b. `ix elab` kernel notes: the axioms of the emitted environment and the missing role binding
  24. Red-team soundness, >64-command fuel, and E12-lite fail-closed hardening
  24b. A universe level that nothing fixes is refused by both elaborators (never defaulted to 0)
  25. Frontend output checked by IxCK in strict mode, with must-reject cases (`ixckSuite`)

  Registered in `Tests/Main.lean`: `frontend` (suites 1-24, which the `run_meta` block below also
  runs when this file is elaborated) and `frontend-ixck` (suite 25, compiled kernel only).
-/
import Lean
import LSpec
import Ix.Frontend
import Ix.Frontend.Circuit.IxonLite
import Ix.Cli.ElabCmd
import Ix.Cli.CheckLeanCmd
import Ix.Frontend.Circuit.Entry
import Ix.Frontend.Circuit.Wire
import Ix.Store
import Ix.Meta
import Ix.EnvScope
import Ix.IxVM.ClaimHarness

open LSpec
open Ix
open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Canon
open Ix.Frontend.Circuit.Wire
open Ix.Frontend.Circuit.Entry

/-! ## 1. Pure Parser Tests (`Text -> Stx`) -/

def testParserBasic : Bool :=
  let src := "
    import #0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
    map Std.Hash := #fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210

    namespace Demo
    infixl:65 \" +++ \" => myAdd
    def idNat (x : Nat) : Nat := x
    end Demo
  "
  match parseSource src with
  | .error _ => false
  | .ok (stx, pEnv) =>
    Syntax.isOfKind stx SyntaxKind.moduleKind &&
    (Syntax.getArgs stx).size >= 4 &&
    pEnv.operators.any (fun op => Sym.beq op.symbol (s% "+++"))

/-! ## 2. Substructural `@[...]` Mode Contract Tests -/

def testSubstructuralContracts : Bool :=
  let src := "
    def linearUnique (@[unique] x : Nat) : @[unique] Nat := x
    def erasedArg (@[erased] ghost : Type) (@[once] y : Nat) : Nat := y
    def affineLocal (@[unique, borrowed] x : Nat) (@[borrowed] y : Nat) : @[borrowed] Nat := y
    def withBorrowLet (x : Nat) : Nat :=
      let @[borrow] b : Nat := x;
      b
  "
  match elabSource src with
  | .error _ => false
  | .ok env =>
    let linName := Name.simple "linearUnique"
    let eraName := Name.simple "erasedArg"
    let affName := Name.simple "affineLocal"
    let borName := Name.simple "withBorrowLet"
    let (linBcs, linRet) := env.binderContracts.get? linName |>.getD (#[], .shared)
    let (eraBcs, _eraRet) := env.binderContracts.get? eraName |>.getD (#[], .shared)
    let (affBcs, affRet) := env.binderContracts.get? affName |>.getD (#[], .shared)
    let borLets := env.letContracts.get? borName |>.getD #[]
    let okLin :=
      linBcs.size == 1 &&
      linBcs[0]! == { uses := .many, value := .unique } &&
      linRet == .unique
    let okEra :=
      eraBcs.size == 2 &&
      eraBcs[0]!.uses == .erased &&
      eraBcs[1]!.uses == .linear
    let okAff :=
      affBcs.size == 2 &&
      affBcs[0]! == { uses := .many, value := .localUnique } &&
      affBcs[1]! == { uses := .many, value := .localShared } &&
      affRet == .localShared
    let okBor :=
      borLets.size == 1 &&
      borLets[0]!.kind == .borrowShared
    let okSemantic := match env.find? linName with
      | some (.defnInfo dval) =>
        match dval.cnst.type with
        | .mdata data (.forallE ..) _ =>
          match Ix.SemanticContract.read data with
          | .ok (.all mode) => mode.input == .unique && mode.result == .unique
          | _ => false
        | _ => false
      | _ => false
    okLin && okEra && okAff && okBor && okSemantic

/-! ## 3. Order-Free & `mutual`-Free Declarations via Tarjan SCC -/

def testOrderFreeAndMutualFree : Bool :=
  let src := "
    def caller (x : Nat) : Nat := callee x

    def callee (x : Nat) : Nat := x

    inductive EvenN : Type
      | zero : EvenN
      | succOdd : OddN → EvenN

    inductive OddN : Type
      | succEven : EvenN → OddN

    class ShowVal (α : Type) : Type where
      tag : α → Nat

    def useShow (x : Nat) : Nat :=
      ShowVal.tag x

    instance instShowNat : ShowVal Nat where
      tag := fun n => n
  "
  match elabSource src with
  | .error _ => false
  | .ok env =>
    env.contains (Name.simple "caller") &&
    env.contains (Name.simple "callee") &&
    env.contains (Name.simple "EvenN") &&
    env.contains (Name.simple "OddN") &&
    env.contains (Name.mkStr2 "EvenN" "rec") &&
    env.contains (Name.mkStr2 "OddN" "rec") &&
    env.contains (Name.simple "useShow") &&
    env.contains (Name.simple "instShowNat")

/-! ## 4. In-Elaborator Canonicalization & Source-Order Tie-Breaking -/

def testConstructorCanonicalization : Bool :=
  let src := "
    inductive RevNat : Type
      | succ : RevNat → RevNat
      | zero : RevNat

    inductive MyBool : Type
      | false : MyBool
      | true : MyBool
  "
  match elabSource src with
  | .error _ => false
  | .ok env =>
    let revZeroOk := match env.find? (Name.mkStr2 "RevNat" "zero") with
      | some (.ctorInfo cv) => cv.cidx == 0
      | _ => false
    let revSuccOk := match env.find? (Name.mkStr2 "RevNat" "succ") with
      | some (.ctorInfo cv) => cv.cidx == 1
      | _ => false
    let revIndOk := match env.find? (Name.simple "RevNat") with
      | some (.inductInfo iv) =>
        iv.ctors == #[Name.mkStr2 "RevNat" "zero", Name.mkStr2 "RevNat" "succ"]
      | _ => false
    let boolFalseOk := match env.find? (Name.mkStr2 "MyBool" "false") with
      | some (.ctorInfo cv) => cv.cidx == 0
      | _ => false
    let boolTrueOk := match env.find? (Name.mkStr2 "MyBool" "true") with
      | some (.ctorInfo cv) => cv.cidx == 1
      | _ => false
    revZeroOk && revSuccOk && revIndOk && boolFalseOk && boolTrueOk

/-! ## 5. Surgery-Free `AuxDecls` & Structure Projections -/

def testAuxDeclsAndStructures : Bool :=
  let src := "
    structure PairNat : Type where
      fst : Nat
      snd : Nat

    def mkPair (a b : Nat) : PairNat :=
      { fst := a, snd := b }

    def sumPair (p : PairNat) : Nat :=
      Nat.add p.fst p.snd

    theorem proj_mkPair_fst (a b : Nat) : Eq (mkPair a b).fst a := by
      rfl
  "
  match elabSource src with
  | .error _ => false
  | .ok env =>
    env.contains (Name.simple "PairNat") &&
    env.contains (Name.mkStr2 "PairNat" "mk") &&
    env.contains (Name.mkStr2 "PairNat" "rec") &&
    env.contains (Name.mkStr2 "PairNat" "recOn") &&
    env.contains (Name.mkStr2 "PairNat" "casesOn") &&
    env.contains (Name.mkStr2 "PairNat" "_ctorIdx") &&
    env.contains (Name.mkStr2 "PairNat" "fst") &&
    env.contains (Name.mkStr2 "PairNat" "snd") &&
    env.contains (Name.simple "proj_mkPair_fst")

/-! ## 6. Structural Recursion (`recOn`) Lowering, Tactics, and `String`/`Nat` Acceleration -/

def testStructuralRecursionAndTactics : Bool :=
  let src := "
    def myAdd (n m : Nat) : Nat
      | 0 => m
      | Nat.succ k => Nat.succ (myAdd k m)

    theorem myAdd_zero_left (m : Nat) : Eq (myAdd 0 m) m := by
      rfl

    theorem myAdd_two_three : Eq (myAdd 2 3) 5 := by
      rfl

    theorem id_prop (P : Prop) (h : P) : P := by
      assumption

    theorem impl_refl (P : Prop) : P → P := by
      intro hp
      exact hp

    theorem str_accel_append : Eq (String.append \"ix-\" \"frontend\") \"ix-frontend\" := by
      rfl

    theorem str_accel_len : Eq (String.length \"hello\") 5 := by
      rfl

    theorem str_accel_utf8 : Eq (String.utf8ByteSize \"hello\") 5 := by
      rfl
  "
  match elabSource src with
  | .error _ => false
  | .ok env =>
    let myAddName := Name.simple "myAdd"
    let isSelfRefFree := match env.find? myAddName with
      | some (.defnInfo dval) =>
        let refs := collectRefsInSet (NameSet.empty.insert myAddName) dval.value
        refs.isEmpty
      | _ => false
    isSelfRefFree &&
    env.contains (Name.simple "myAdd_zero_left") &&
    env.contains (Name.simple "myAdd_two_three") &&
    env.contains (Name.simple "id_prop") &&
    env.contains (Name.simple "impl_refl") &&
    env.contains (Name.simple "str_accel_append") &&
    env.contains (Name.simple "str_accel_len") &&
    env.contains (Name.simple "str_accel_utf8")

/-! ## 6b. Pure Tactic Engine (`Ix.Frontend.Elab.Tactic`) -/

def testPureTacticEngineResult : Except String Bool :=
  let src := "
    def myAdd (n m : Nat) : Nat
      | 0 => m
      | Nat.succ k => Nat.succ (myAdd k m)

    theorem myAdd_zero_right (n : Nat) : myAdd n 0 = n := by
      induction n with
      | zero => rfl
      | succ k ih => rw [ih]

    theorem myAdd_zero_right_case (n : Nat) : myAdd n 0 = n := by
      induction n
      case zero => rfl
      case succ k ih =>
        rw [ih]
        done

    theorem eq_symm_trans (a b c : Nat) (h1 : a = b) (h2 : b = c) : c = a := by
      symm
      trans b
      · exact h1
      · exact h2

    theorem eq_congr_succ (a b : Nat) (h : a = b) : Nat.succ a = Nat.succ b := by
      congr
      exact h

    theorem rw_backward_and_at (P : Nat → Prop) (a b : Nat) (h : a = b) (hp : P a) : P b := by
      rw [h] at hp
      exact hp

    theorem rw_rev (a b : Nat) (h : a = b) : b = a := by
      rw [← h]

    theorem and_comm_tac (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
      cases h with
      | intro hp hq =>
        constructor
        · exact hq
        · exact hp

    theorem or_comm_tac (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
      cases h with
      | inl hp =>
        right
        exact hp
      | inr hq =>
        left
        exact hq

    theorem comb_and_then (P : Prop) (hp : P) : P ∧ P := by
      constructor <;> assumption

    theorem comb_first_try (P Q : Prop) (hq : Q) : P ∨ Q := by
      first
      | left; assumption
      | right; try rfl; assumption

    theorem absurd_tac (P Q : Prop) (hp : P) (hnp : ¬ P) : Q := by
      contradiction

    theorem exfalso_tac (P : Prop) (h : False) : P := by
      exfalso
      exact h

    theorem exists_witness : Exists (fun (n : Nat) => myAdd n 2 = 5) := by
      exists 3

    theorem have_let_show_simp (n : Nat) (h : n = 4) : myAdd 1 n = 5 := by
      let m : Nat := 1
      have hm : m = 1 := (by rfl)
      show myAdd 1 n = 5
      simp [h]
  "
  match compileSourceToIxon src "<tactics.ix>" IxElabEnv.empty defaultParserEnv true with
  | .error e => .error e
  | .ok (_stx, env, _ixonEnv, cenv) =>
    .ok (
      cenv.ungrounded.isEmpty &&
      env.contains (Name.simple "myAdd_zero_right") &&
      env.contains (Name.simple "myAdd_zero_right_case") &&
      env.contains (Name.simple "eq_symm_trans") &&
      env.contains (Name.simple "eq_congr_succ") &&
      env.contains (Name.simple "rw_backward_and_at") &&
      env.contains (Name.simple "rw_rev") &&
      env.contains (Name.simple "and_comm_tac") &&
      env.contains (Name.simple "or_comm_tac") &&
      env.contains (Name.simple "comb_and_then") &&
      env.contains (Name.simple "comb_first_try") &&
      env.contains (Name.simple "absurd_tac") &&
      env.contains (Name.simple "exfalso_tac") &&
      env.contains (Name.simple "exists_witness") &&
      env.contains (Name.simple "have_let_show_simp")
    )

def testPureTacticEngine : Bool :=
  match testPureTacticEngineResult with
  | .ok b => b
  | .error _ => false

/-! ## 6c. Advanced Frontend Features (`where`, `let rec`, Auto-Implicits, `deriving`, `extends`, `@[simp]`, `Coe`, Custom Operators) -/

def testAdvancedFrontendResult : Except String Bool :=
  let src := "
    def polyId (x : α) : α := x
    def polyConst (x : α) (y : β) : α := x

    theorem polyId_nat : polyId 7 = 7 := by rfl

    def doubleWithWhere (n : Nat) : Nat :=
      helper n
    where
      helper (k : Nat) : Nat
        | 0 => 0
        | Nat.succ m => Nat.succ (Nat.succ (helper m))

    theorem doubleWithWhere_three : doubleWithWhere 3 = 6 := by rfl

    def sumDownLetRec (n : Nat) : Nat :=
      let rec loop (k : Nat) : Nat
        | 0 => 0
        | Nat.succ m => Nat.add (Nat.succ m) (loop m);
      loop n

    theorem sumDownLetRec_three : sumDownLetRec 3 = 6 := by rfl

    inductive Color : Type
      | red : Color
      | green : Color
      | blue : Color
      deriving Inhabited, BEq

    structure Point2D : Type where
      x : Nat
      y : Nat
      deriving Inhabited, BEq

    theorem color_default_eq : (default : Color) = Color.red := by rfl
    theorem color_beq_self : (Color.green == Color.green) = true := by rfl
    theorem color_beq_diff : (Color.red == Color.blue) = false := by rfl
    theorem point_default_x : (default : Point2D).x = 0 := by rfl
    theorem point_beq_check : (Point2D.mk 2 3 == Point2D.mk 2 3) = true := by rfl

    structure BaseX : Type where
      x : Nat

    structure LeftXY extends BaseX : Type where
      y : Nat

    structure RightXZ extends BaseX : Type where
      z : Nat

    structure DiamondXYZ extends LeftXY, RightXZ : Type where
      w : Nat

    def sumFromLeft (p : LeftXY) : Nat := Nat.add p.x p.y

    def mkDiamond : DiamondXYZ :=
      { x := 10, y := 20, z := 30, w := 40 }

    theorem diamond_coerces_to_left : sumFromLeft mkDiamond = 30 := by rfl

    @[reducible] def addOne (n : Nat) : Nat := Nat.succ n
    prefix:75 \"+++\" => addOne
    postfix:80 \"!+\" => addOne
    infixl:65 \" <+> \" => Nat.add

    theorem custom_ops_reduce : (+++ 2 !+ <+> 1) = 5 := by rfl

    def tagVal (n : Nat) : Nat := n
    @[simp] theorem tagVal_four : tagVal 4 = 4 := by rfl

    theorem simp_uses_attr : tagVal 4 = 4 := by
      simp

    structure WrappedNat : Type where
      unbox : Nat

    instance instCoeWrappedNat : Coe WrappedNat Nat where
      coe w := w.unbox

    def takeNat (n : Nat) : Nat := n

    theorem coe_wrapped_nat : takeNat (WrappedNat.mk 42) = 42 := by rfl
  "
  match compileSourceToIxon src "<advanced.ix>" IxElabEnv.empty defaultParserEnv true with
  | .error e => .error e
  | .ok (_stx, env, _ixonEnv, cenv) =>
    .ok (
      cenv.ungrounded.isEmpty &&
      env.contains (Name.simple "polyId") &&
      env.contains (Name.simple "doubleWithWhere") &&
      env.contains (Name.simple "sumDownLetRec") &&
      env.contains (Name.simple "instInhabitedColor") &&
      env.contains (Name.simple "instBEqColor") &&
      env.contains (Name.simple "instInhabitedPoint2D") &&
      env.contains (Name.simple "instBEqPoint2D") &&
      env.contains (Name.mkStr2 "DiamondXYZ" "toLeftXY") &&
      env.contains (Name.mkStr2 "DiamondXYZ" "toRightXZ") &&
      env.contains (Name.simple "diamond_coerces_to_left") &&
      env.contains (Name.simple "custom_ops_reduce") &&
      env.contains (Name.simple "simp_uses_attr") &&
      env.contains (Name.simple "coe_wrapped_nat")
    )

def testAdvancedFrontend : Bool :=
  match testAdvancedFrontendResult with
  | .ok b => b
  | .error _ => false

/-! ## 7. Programmable Module Import Mapping (`map Name := #<hash>`) & `ElabClaim` -/

def testImportMapAndElabClaim : Bool := Id.run do
  let baseSrc := "def baseVal : Nat := 42"
  match compileSourceToIxon baseSrc "<base>" IxElabEnv.empty defaultParserEnv true with
  | .error _ => return false
  | .ok (_stx, baseElabEnv, _ixonEnv, _cenv) =>
    let some baseCi := baseElabEnv.find? (Name.simple "baseVal") | return false
    let baseAddr := Address.blake3 "0123456789abcdef0123456789abcdef".toUTF8
    let initEnv := baseElabEnv.registerImportedConst baseAddr baseCi
    let hexAddr := toString baseAddr
    let clientSrc := s!"
      map Ext.answer := #{hexAddr}
      def doubleAnswer : Nat := Ext.answer
    "
    let importMapOk := match elabSource clientSrc "<client>" initEnv true with
      | .error _ => false
      | .ok clientEnv => clientEnv.contains (Name.simple "doubleAnswer")
    let claimOk := match mkElabClaimFromSource baseSrc "<base>" IxElabEnv.empty defaultParserEnv true with
      | .error _ => false
      | .ok (claim, _, _, _) =>
        let bytes := Ixon.ElabClaim.ser claim
        let roundtripOk := match Ixon.ElabClaim.de bytes with
          | .ok claim' => claim == claim'
          | .error _ => false
        let verifyOk := match verifyElabClaimPure claim baseSrc "<base>" IxElabEnv.empty defaultParserEnv with
          | .ok b => b
          | .error _ => false
        let tamperOk := match verifyElabClaimPure claim "def baseVal : Nat := 43" "<base>" IxElabEnv.empty defaultParserEnv with
          | .ok b => !b
          | .error _ => false
        roundtripOk && verifyOk && tamperOk
    return importMapOk && claimOk

/-! ## 8. Kernel-Level `rfl` Reduction Proofs (`parseSource`, `buildModuleIndex`, `elabModuleSyntax`) -/

/-- Lean's kernel reduces pure `Sym` lexer & number scanner by definitional equality (`rfl`). -/
theorem kernel_lexer_reduces :
    let ctx := InputContext.mkInputContextFromBytes (s% "  def idNat := 42")
    let (bs0, pos0, _) := skipWhitespaceBytes ctx.byteCount 32 ctx.bytes 0 false
    let tok := match scanOneIdentComponentBytes bs0 pos0 with
      | some (sym, _, p) => some (sym, p)
      | none => none
    (tok, parseDecDigitsBytes (s% "42") 0 false) = (some (s% "def", 5), some 42) := rfl

/-- Lean's kernel reduces `tarjanCondensation` (Tarjan SCC + topological sort) by `rfl`. -/
theorem kernel_tarjan_scc_reduces :
    (match tarjanCondensation #[#[1], #[2], #[1]] with
     | some c => c.comps
     | none   => #[]) = #[#[1, 2], #[0]] := rfl

theorem str_accel_append_reduces :
    String.append "ix-" "frontend" = "ix-frontend" := rfl

theorem str_accel_length_reduces :
    String.length "ix-frontend" = 11 := rfl

theorem str_accel_utf8_reduces :
    String.utf8ByteSize "ix-frontend" = 11 := rfl

/-- Minimal `IxParserEnv` for kernel-level `rfl` reduction of `parseSource` and `elabModuleSyntax`. -/
def minKernelParserEnv : IxParserEnv :=
  { tokens    := Trie.ofSymbols [s% "(", s% ")", s% ":", s% ":="]
    keywords  := (Trie.empty.insert (s% "def") true).insert (s% "Type") true
    operators := [] }

def kernelParseCheck : Bool :=
  match parseSource "def id (x : Type) : Type := x" "<kernel>" minKernelParserEnv with
  | .ok (stx, _) => (Syntax.getArgs stx).size == 1
  | .error _ => false

def kernelScopeCheck : Bool :=
  match do
    let (stx, _) ← parseSource "def id (x : Type) : Type := x" "<kernel>" minKernelParserEnv
    buildModuleIndex stx
  with
  | .ok modIdx => modIdx.decls.size == 1
  | .error _ => false

def kernelElabCheck : Bool :=
  match do
    let (stx, _) ← parseSource "def id (x : Type) : Type := x" "<kernel>" minKernelParserEnv
    elabModuleSyntax stx IxElabEnv.empty false
  with
  | .ok env => env.consts.contains (Name.simple "id")
  | .error _ => false

/-! ## 8b. Fermat's Last Theorem Proposition (`AnthropicFLT` `FinalCheck.lean`) Elaboration -/

/-- Exact human-readable source text of the Fermat's Last Theorem proposition from `FinalCheck.lean`. -/
def fltSourceText : String :=
  "axiom flt_pinned (n : ℕ) (hn : 3 ≤ n) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a ^ n + b ^ n ≠ c ^ n\ndef FermatLastTheorem : Prop := ∀ n : ℕ, n > 2 → ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n"

/-- Focused `IxParserEnv` for fast kernel-level `rfl` reduction of `fltSourceText`. -/
def fltKernelParserEnv : IxParserEnv :=
  { tokens := Trie.ofSymbols [s% "(", s% ")", s% ":", s% ":=", s% ",", s% "→", s% "∀", s% "≤", s% "<", s% ">", s% "^", s% "+", s% "≠"]
    keywords := (((Trie.empty.insert (s% "axiom") true).insert (s% "def") true).insert (s% "Prop") true).insert (s% "∀") true
    operators := [
      { symbol := s% "^", prec := 80, fixity := .infixr, kind := SyntaxKindF.binOpTerm, targetFn := some (FName.mkStr2 (s% "HPow") (s% "hPow")) },
      { symbol := s% "+", prec := 65, fixity := .infixl, kind := SyntaxKindF.binOpTerm, targetFn := some (FName.mkStr2 (s% "HAdd") (s% "hAdd")) },
      { symbol := s% "≤", prec := 50, fixity := .infixn, kind := SyntaxKindF.binOpTerm, targetFn := some (FName.mkStr2 (s% "LE") (s% "le")) },
      { symbol := s% "<", prec := 50, fixity := .infixn, kind := SyntaxKindF.binOpTerm, targetFn := some (FName.mkStr2 (s% "LT") (s% "lt")) },
      { symbol := s% ">", prec := 50, fixity := .infixn, kind := SyntaxKindF.binOpTerm, targetFn := some (FName.mkStr2 (s% "GT") (s% "gt")) },
      { symbol := s% "≠", prec := 50, fixity := .infixn, kind := SyntaxKindF.binOpTerm, targetFn := some (FName.simple (s% "Ne")) }
    ] }

def mkExpectedFltExprs : Ix.Expr × Ix.Expr :=
  let z := Ix.Frontend.Level.mkZero
  let one := Ix.Frontend.Level.mkSucc z
  let nat := Ix.Frontend.Expr.mkConst (Name.simple "Nat") #[]
  let mkNatOfNat (k : Nat) : Ix.Expr :=
    let raw := Ix.Frontend.Expr.mkNatLit k
    let inst := Ix.Frontend.Expr.mkApp (Ix.Frontend.Expr.mkConst (Name.simple "instOfNatNat") #[]) raw
    Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.mkStr2 "OfNat" "ofNat") #[z]) #[nat, raw, inst]
  let mkNatPow (base exp : Ix.Expr) : Ix.Expr :=
    let instNatPow := Ix.Frontend.Expr.mkConst (Name.simple "instNatPowNat") #[]
    let instPow := Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.simple "instPowNat") #[z]) #[nat, instNatPow]
    let instHPow := Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.simple "instHPow") #[z, z]) #[nat, nat, instPow]
    Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.mkStr2 "HPow" "hPow") #[z, z, z]) #[nat, nat, nat, instHPow, base, exp]
  let mkNatAdd (lhs rhs : Ix.Expr) : Ix.Expr :=
    let instAdd := Ix.Frontend.Expr.mkConst (Name.simple "instAddNat") #[]
    let instHAdd := Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.simple "instHAdd") #[z]) #[nat, instAdd]
    Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.mkStr2 "HAdd" "hAdd") #[z, z, z]) #[nat, nat, nat, instHAdd, lhs, rhs]
  let mkNatNe (lhs rhs : Ix.Expr) : Ix.Expr :=
    Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.simple "Ne") #[one]) #[nat, lhs, rhs]
  let mkNatLe (lhs rhs : Ix.Expr) : Ix.Expr :=
    let instLE := Ix.Frontend.Expr.mkConst (Name.simple "instLENat") #[]
    Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.mkStr2 "LE" "le") #[z]) #[nat, instLE, lhs, rhs]
  let mkNatLt (lhs rhs : Ix.Expr) : Ix.Expr :=
    let instLT := Ix.Frontend.Expr.mkConst (Name.simple "instLTNat") #[]
    Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.mkStr2 "LT" "lt") #[z]) #[nat, instLT, lhs, rhs]
  let mkNatGt (lhs rhs : Ix.Expr) : Ix.Expr :=
    let instLT := Ix.Frontend.Expr.mkConst (Name.simple "instLTNat") #[]
    Ix.Frontend.Expr.mkAppN (Ix.Frontend.Expr.mkConst (Name.mkStr2 "GT" "gt") #[z]) #[nat, instLT, lhs, rhs]
  let body :=
    mkNatNe
      (mkNatAdd (mkNatPow (Ix.Frontend.Expr.mkBVar 5) (Ix.Frontend.Expr.mkBVar 7)) (mkNatPow (Ix.Frontend.Expr.mkBVar 4) (Ix.Frontend.Expr.mkBVar 7)))
      (mkNatPow (Ix.Frontend.Expr.mkBVar 3) (Ix.Frontend.Expr.mkBVar 7))
  let lit0 := mkNatOfNat 0
  let lit2 := mkNatOfNat 2
  let lit3 := mkNatOfNat 3
  let pinnedTy :=
    Ix.Frontend.Expr.mkForallE (Name.simple "n") nat
      (Ix.Frontend.Expr.mkForallE (Name.simple "hn") (mkNatLe lit3 (Ix.Frontend.Expr.mkBVar 0))
        (Ix.Frontend.Expr.mkForallE (Name.simple "a") nat
          (Ix.Frontend.Expr.mkForallE (Name.simple "b") nat
            (Ix.Frontend.Expr.mkForallE (Name.simple "c") nat
              (Ix.Frontend.Expr.mkForallE (Name.simple "ha") (mkNatLt lit0 (Ix.Frontend.Expr.mkBVar 2))
                (Ix.Frontend.Expr.mkForallE (Name.simple "hb") (mkNatLt lit0 (Ix.Frontend.Expr.mkBVar 2))
                  (Ix.Frontend.Expr.mkForallE (Name.simple "hc") (mkNatLt lit0 (Ix.Frontend.Expr.mkBVar 2))
                    body .default) .default) .default) .default) .default) .default) .default) .default
  let fltDefVal :=
    Ix.Frontend.Expr.mkForallE (Name.simple "n") nat
      (Ix.Frontend.Expr.mkForallE Ix.Frontend.Name.mkAnon (mkNatGt (Ix.Frontend.Expr.mkBVar 0) lit2)
        (Ix.Frontend.Expr.mkForallE (Name.simple "a") nat
          (Ix.Frontend.Expr.mkForallE (Name.simple "b") nat
            (Ix.Frontend.Expr.mkForallE (Name.simple "c") nat
              (Ix.Frontend.Expr.mkForallE Ix.Frontend.Name.mkAnon (mkNatNe (Ix.Frontend.Expr.mkBVar 2) lit0)
                (Ix.Frontend.Expr.mkForallE Ix.Frontend.Name.mkAnon (mkNatNe (Ix.Frontend.Expr.mkBVar 2) lit0)
                  (Ix.Frontend.Expr.mkForallE Ix.Frontend.Name.mkAnon (mkNatNe (Ix.Frontend.Expr.mkBVar 2) lit0)
                    body .default) .default) .default) .default) .default) .default) .default) .default
  (pinnedTy, fltDefVal)

def kernelFltPropCheck : Bool :=
  match do
    let (stx, _) ← parseSource fltSourceText "<FinalCheck.ix>" fltKernelParserEnv
    elabModuleSyntax stx (seedLeanInitArith IxElabEnv.empty) false
  with
  | .ok env =>
    let (expPinnedTy, expFltVal) := mkExpectedFltExprs
    let okPinned := match env.find? (Name.simple "flt_pinned") with
      | some (.axiomInfo aval) => aval.cnst.type == expPinnedTy
      | _ => false
    let okDef := match env.find? (Name.simple "FermatLastTheorem") with
      | some (.defnInfo dval) =>
        dval.cnst.type == Ix.Frontend.Expr.mkProp &&
        dval.value == expFltVal
      | _ => false
    okPinned && okDef
  | .error _ => false

def fltPropHints : Ix.Frontend.Elab.ElabHints :=
  let (expPinnedTy, expFltVal) := mkExpectedFltExprs
  let h0 := Ix.Frontend.Elab.ElabHints.empty
  let h1 := h0.insert {
    fullName    := Name.simple "flt_pinned"
    levelParams := #[]
    «type»      := expPinnedTy
    value?      := none
  }
  h1.insert {
    fullName    := Name.simple "FermatLastTheorem"
    levelParams := #[]
    «type»      := Ix.Frontend.Expr.mkProp
    value?      := some expFltVal
    defKind     := .defn
    hints       := .regular 1
  }

def kernelFltHintedCheck : Bool :=
  match do
    let (stx, _) ← parseSource fltSourceText "<FinalCheck.ix>" fltKernelParserEnv
    elabModuleWithHints stx fltPropHints (seedLeanInitArith IxElabEnv.empty) false
  with
  | .ok env =>
    let (expPinnedTy, expFltVal) := mkExpectedFltExprs
    let okPinned := match env.find? (Name.simple "flt_pinned") with
      | some (.axiomInfo aval) => aval.cnst.type == expPinnedTy
      | _ => false
    let okDef := match env.find? (Name.simple "FermatLastTheorem") with
      | some (.defnInfo dval) =>
        dval.cnst.type == Ix.Frontend.Expr.mkProp &&
        dval.value == expFltVal
      | _ => false
    okPinned && okDef
  | .error _ => false

def testFltPropositionElab : Bool :=
  match elabSource fltSourceText "<FinalCheck.ix>" (seedLeanInitArith IxElabEnv.empty) false with
  | .ok env =>
    let (expPinnedTy, expFltVal) := mkExpectedFltExprs
    let okPinned := match env.find? (Name.simple "flt_pinned") with
      | some (.axiomInfo aval) =>
        aval.cnst.type == expPinnedTy &&
        (Ix.Frontend.Expr.rehash aval.cnst.type).getHash == (Ix.Frontend.Expr.rehash expPinnedTy).getHash
      | _ => false
    let okDef := match env.find? (Name.simple "FermatLastTheorem") with
      | some (.defnInfo dval) =>
        dval.cnst.type == Ix.Frontend.Expr.mkProp &&
        dval.value == expFltVal &&
        (Ix.Frontend.Expr.rehash dval.value).getHash == (Ix.Frontend.Expr.rehash expFltVal).getHash
      | _ => false
    okPinned && okDef
  | .error _ => false

-- Verify `kernel_parse_reduces`, `kernel_scope_reduces`, `kernel_elab_reduces`, `kernel_flt_prop_reduces`,
-- and `kernel_flt_hinted_reduces` directly in Lean's C++ kernel with `@Eq.refl Bool true`.
run_meta do
  let boolTy := Lean.mkConst ``Bool
  let trueVal := Lean.mkConst ``Bool.true
  let eqReflTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ Lean.Level.zero]) boolTy trueVal
  for (thmName, lhsConst) in [
    (`kernel_parse_reduces,      ``kernelParseCheck),
    (`kernel_scope_reduces,      ``kernelScopeCheck),
    (`kernel_elab_reduces,       ``kernelElabCheck),
    (`kernel_flt_prop_reduces,   ``kernelFltPropCheck),
    (`kernel_flt_hinted_reduces, ``kernelFltHintedCheck)
  ] do
    let eqTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.succ Lean.Level.zero]) boolTy (Lean.mkConst lhsConst) trueVal
    Lean.addDecl (.thmDecl {
      name := thmName
      levelParams := []
      «type» := eqTy
      value := eqReflTrue
    })

/-! ## 8c. Test 11: `IxVCS` AST & Type-Aware Module Merge Engine (`Ix.Frontend.Merge`) -/

def testIxVCSMergeEngineResult : Except String Bool := do
  let surfaceConflictSrc := "
    #merge
      | _1 => def Acme.foobar : Nat := 42
      | _2 => def Acme.foobar : String := \"hello\"
    end
    def Acme.use1 : Nat := Acme.foobar.#merge._1 + 8
    def Acme.use2 : String := Acme.foobar.#merge._2
    theorem Acme.use1_eq : Eq Acme.use1 50 := by rfl
  "
  let (stxSurf, _) ← parseSource surfaceConflictSrc "<surface_conflict>"
  let modIdxSurf ← buildModuleIndex stxSurf
  let variantsSurf := modIdxSurf.findConflictVariants (Name.mkStr2 "Acme" "foobar")
  if variantsSurf.length != 2 then
    throw s!"11A failed: expected 2 conflict variants for Acme.foobar, got {variantsSurf.length}"
  let envSurf ← elabSource surfaceConflictSrc "<surface_conflict>"
  let nFoobar1 := Name.mkMergeVariant (Name.mkStr2 "Acme" "foobar") "_1"
  let nFoobar2 := Name.mkMergeVariant (Name.mkStr2 "Acme" "foobar") "_2"
  if !envSurf.contains nFoobar1 || !envSurf.contains nFoobar2 || !envSurf.contains (Name.mkStr2 "Acme" "use1_eq") then
    throw "11A failed: surface #merge block did not elaborate expected conflict variants"

  let srcX := "
    def Acme.sharedBase : Nat := 100
    def Acme.foobar : Nat := 42
    def Acme.useInX : Nat := Acme.foobar + Acme.sharedBase
  "
  let srcY := "
    def Acme.sharedBase : Nat := 100
    def Acme.foobar : String := \"hello\"
    def Acme.useInY : String := Acme.foobar
  "
  let outXY ← mergeSource2 srcX srcY .mergeIndexed
  let outYX ← mergeSource2 srcY srcX .mergeIndexed
  if outXY.conflicts.size != 1 then
    throw s!"11B failed: expected 1 conflict in outXY, got {outXY.conflicts.size}"
  let namesXY := outXY.sched.modIdx.decls.toList.map (·.fullName)
  let namesYX := outYX.sched.modIdx.decls.toList.map (·.fullName)
  if namesXY != namesYX then
    throw "11B failed: mergeSource2 is not commutative on declaration names"
  let envXY ← outXY.elaborate
  let envYX ← outYX.elaborate
  if !envXY.contains nFoobar1 || !envXY.contains nFoobar2 ||
     !envXY.contains (Name.mkStr2 "Acme" "useInX") || !envXY.contains (Name.mkStr2 "Acme" "useInY") ||
     !envXY.contains (Name.mkStr2 "Acme" "sharedBase") then
    throw "11B failed: merged module missing expected declarations"
  for nm in namesXY do
    match envXY.find? nm, envYX.find? nm with
    | some ci1, some ci2 =>
      let c1 := (Ix.Frontend.Expr.ConstantInfo.rehash ci1).getCnst
      let c2 := (Ix.Frontend.Expr.ConstantInfo.rehash ci2).getCnst
      if c1.name.getHash != c2.name.getHash || c1.type.getHash != c2.type.getHash then
        throw s!"11B failed: constant {Name.toStringTotal nm} has different Merkle hash under XY vs YX"
    | _, _ =>
      throw s!"11B failed: constant {Name.toStringTotal nm} missing in elaborated env"

  let outXX ← mergeSource2 srcX srcX .mergeIndexed
  if !outXX.conflicts.isEmpty then
    throw "11B failed: mergeSource2 srcX srcX was not idempotent (produced conflicts)"

  let outPref ← mergeSource2 srcX srcY (.namespacePrefix (Name.simple "X") (Name.simple "Y"))
  let envPref ← outPref.elaborate
  if !envPref.contains (Name.mkStr3 "X" "Acme" "foobar") ||
     !envPref.contains (Name.mkStr3 "Y" "Acme" "foobar") then
    throw "11B failed: namespacePrefix mode did not produce X.Acme.foobar and Y.Acme.foobar"

  let indX := "
    namespace Acme
    inductive Expr : Type
      | lit (n : Nat) : Expr
      | add (a b : Expr) : Expr
    def eval (e : Expr) : Nat
      | Expr.lit n => n
      | Expr.add a b => eval a + eval b
    def testEvalX : Nat := eval (Expr.add (Expr.lit 2) (Expr.lit 3))
    end Acme
  "
  let indY := "
    namespace Acme
    inductive Expr : Type
      | flag (b : Bool) : Expr
    def eval (e : Expr) : Bool
      | Expr.flag b => b
    def testEvalY : Bool := eval (Expr.flag true)
    end Acme
  "
  let outInd ← mergeSource2 indX indY .mergeIndexed
  let envInd ← outInd.elaborate
  let nExpr1 := Name.mkMergeVariant (Name.mkStr2 "Acme" "Expr") "_1"
  let nExpr2 := Name.mkMergeVariant (Name.mkStr2 "Acme" "Expr") "_2"
  let nEval1 := Name.mkMergeVariant (Name.mkStr2 "Acme" "eval") "_1"
  let nEval2 := Name.mkMergeVariant (Name.mkStr2 "Acme" "eval") "_2"
  if !envInd.contains nExpr1 || !envInd.contains nExpr2 ||
     !envInd.contains nEval1 || !envInd.contains nEval2 ||
     !envInd.contains (Name.mkStr2 "Acme" "testEvalX") ||
     !envInd.contains (Name.mkStr2 "Acme" "testEvalY") then
    throw "11C failed: inductive + pattern-matching merge missing expected declarations"

  let thmBranch1 := "
    def Acme.double (n : Nat) : Nat := n + n
    theorem Acme.double_two : Eq (Acme.double 2) 4 := by rfl
  "
  let thmBranch2 := "
    def Acme.double (n : Nat) : Nat := n + n
    theorem Acme.double_two : Eq (Acme.double 2) 4 := Eq.refl 4
  "
  let outThm ← mergeSource2 thmBranch1 thmBranch2 .mergeIndexed
  if !outThm.conflicts.isEmpty then
    throw s!"11D failed: proof-irrelevant theorem merge produced {outThm.conflicts.size} conflicts instead of 0"
  let envThm ← outThm.elaborate
  if !envThm.contains (Name.mkStr2 "Acme" "double_two") then
    throw "11D failed: unified theorem Acme.double_two missing"

  let base3 := "
    def Acme.foobar : Nat := 1
  "
  let left3B := "
    def Acme.foobar : Nat := 2
    def Acme.leftCaller : Nat := Acme.foobar + 100
  "
  let right3B := "
    def Acme.foobar : Nat := 1
    def Acme.rightCaller : Nat := Acme.foobar + 10
  "
  let out3B ← mergeSource3 base3 left3B right3B .mergeIndexed
  if !out3B.conflicts.isEmpty then
    throw s!"11E (Case B) failed: expected 0 conflicts on fast-forward body update, got {out3B.conflicts.size}"
  let env3B ← out3B.elaborate
  if !env3B.contains (Name.mkStr2 "Acme" "foobar") ||
     !env3B.contains (Name.mkStr2 "Acme" "leftCaller") ||
     !env3B.contains (Name.mkStr2 "Acme" "rightCaller") then
    throw "11E (Case B) failed: fast-forwarded module missing expected declarations"

  let right3C := "
    def Acme.foobar : Nat := 1
    theorem Acme.right_eq : Eq (Acme.foobar + 10) 11 := by rfl
  "
  let out3C ← mergeSource3 base3 left3B right3C .mergeIndexed
  if out3C.conflicts.size != 1 || !(out3C.conflicts.getD 0 default).isSemanticConflict then
    throw s!"11F (Case C) failed: expected 1 semantic conflict when body change breaks caller rfl proof, got {out3C.conflicts.size}"
  let env3C ← out3C.elaborate
  if !env3C.contains nFoobar1 || !env3C.contains nFoobar2 ||
     !env3C.contains (Name.mkStr2 "Acme" "leftCaller") ||
     !env3C.contains (Name.mkStr2 "Acme" "right_eq") then
    throw "11F (Case C) failed: semantic conflict split did not preserve both leftCaller and right_eq"

  let left3D := "
    def Acme.foobar : String := \"changed\"
    def Acme.leftStr : String := Acme.foobar
  "
  let out3D ← mergeSource3 base3 left3D right3B .mergeIndexed
  if out3D.conflicts.size != 1 || !(out3D.conflicts.getD 0 default).isSemanticConflict then
    throw s!"11G (Case D) failed: expected 1 semantic conflict when type change breaks caller, got {out3D.conflicts.size}"
  let env3D ← out3D.elaborate
  if !env3D.contains nFoobar1 || !env3D.contains nFoobar2 ||
     !env3D.contains (Name.mkStr2 "Acme" "leftStr") ||
     !env3D.contains (Name.mkStr2 "Acme" "rightCaller") then
    throw "11G (Case D) failed: type-change conflict split did not preserve both leftStr and rightCaller"

  let baseMatch := "
    inductive Tag : Type
      | a : Tag
      | b : Tag
    def evalTag (t : Tag) : Nat
      | Tag.a => 1
      | Tag.b => 2
  "
  let leftMatch := "
    inductive Tag : Type
      | a : Tag
      | b : Tag
    def evalTag (t : Tag) : Nat
      | Tag.a => 10
      | Tag.b => 2
  "
  let rightMatch := "
    inductive Tag : Type
      | a : Tag
      | b : Tag
    def evalTag (t : Tag) : Nat
      | Tag.a => 1
      | Tag.b => 20
  "
  let outMatch ← mergeSource3 baseMatch leftMatch rightMatch .mergeIndexed
  if !outMatch.conflicts.isEmpty then
    throw s!"11H failed: expected 0 conflicts on disjoint match-arm 3-way splice, got {outMatch.conflicts.size}"
  let envMatch ← outMatch.elaborate
  if !envMatch.contains (Name.simple "evalTag") then
    throw "11H failed: spliced evalTag missing in elaborated env"

  let resolvedSched ← resolveConflictVariant out3C.sched (Name.mkStr2 "Acme" "foobar")
    (match out3C.rightRenaming.get? (Name.mkStr2 "Acme" "foobar") with
     | some rName => match Name.splitMergeVariant? rName with
       | some (_, tag, []) => tag
       | _ => "_2"
     | none => "_2")
  let resolvedEnv ← match elabModuleSchedule resolvedSched IxElabEnv.empty true with
    | .ok e => pure e
    | .error err => throw s!"11I failed: resolved schedule failed to elaborate: {err}"
  if !resolvedEnv.contains (Name.mkStr2 "Acme" "foobar") ||
     resolvedEnv.contains nFoobar1 || resolvedEnv.contains nFoobar2 then
    throw "11I failed: resolveConflictVariant did not collapse conflict variants back to Acme.foobar"

  return true

def testIxVCSMergeEngine : Bool :=
  match testIxVCSMergeEngineResult with
  | .ok b    => b
  | .error _ => false

/-! ## 9. Step 1: Closure Certification Gate (`parseSource`, `elabSource`, `mergeSource2`, `mergeSource3`) -/

def checkClosureCertification (leanEnv : Lean.Environment) : Bool × String := Id.run do
  let parseClosure : List (Lean.Name × Lean.ConstantInfo) := Ix.EnvScope.collectDeps leanEnv [``parseSource]
  let elabClosure  : List (Lean.Name × Lean.ConstantInfo) :=
    Ix.EnvScope.collectDeps leanEnv [``elabSource, ``elabSourceWithHints, ``mergeSource2, ``mergeSource3, ``formatSyntax, ``elabModuleDAG]
  let isBad (ci : Lean.ConstantInfo) : Option String :=
    match ci with
    | .defnInfo v =>
      match v.safety with
      | .unsafe  => some "unsafe def"
      | .partial => some "partial def"
      | .safe    => none
    | .opaqueInfo v => if v.isUnsafe then some "unsafe opaque" else none
    | .axiomInfo v  => if v.isUnsafe then some "unsafe axiom" else none
    | .inductInfo v => if v.isUnsafe then some "unsafe induct" else none
    | .ctorInfo v   => if v.isUnsafe then some "unsafe ctor" else none
    | .recInfo v    => if v.isUnsafe then some "unsafe rec" else none
    | _ => none
  let badParse := parseClosure.filterMap fun (p : Lean.Name × Lean.ConstantInfo) => (isBad p.2).map (fun r => (p.1, r))
  let badElab  := elabClosure.filterMap fun (p : Lean.Name × Lean.ConstantInfo) => (isBad p.2).map (fun r => (p.1, r))
  let allowedAxioms : List Lean.Name := [``propext, ``Quot.sound, ``Classical.choice]
  let axiomsElab := elabClosure.filterMap fun (p : Lean.Name × Lean.ConstantInfo) =>
    match p.2 with
    | .axiomInfo _ => some p.1
    | _ => none
  let disallowedAxioms := axiomsElab.filter fun a => !allowedAxioms.contains a
  let bannedOpaques : List String := [
    "Lean.opaqueId",
    "WellFounded.opaqueFix",
    "_private.Init.While.0.Lean.Loop.forIn.loop",
    "_private.Init.While.0.repeatM.impl",
    "Blake3.Rust.Hasher.init",
    "String.append",
    "String.Internal.append"
  ]
  let mut bannedCallers : List (String × List Lean.Name) := []
  for targetOpaqueStr in bannedOpaques do
    let callers := elabClosure.filterMap fun (p : Lean.Name × Lean.ConstantInfo) =>
      if p.1 == `mkPanicMessageWithDecl then
        none
      else
        match p.2.value? (allowOpaque := true) with
        | some v => if v.getUsedConstants.any (fun (c : Lean.Name) => c.toString == targetOpaqueStr) then some p.1 else none
        | none => none
    if !callers.isEmpty then
      bannedCallers := (targetOpaqueStr, callers) :: bannedCallers
  let ok := badParse.isEmpty && badElab.isEmpty && disallowedAxioms.isEmpty && bannedCallers.isEmpty
  let summary :=
    s!"[Step 1: Closure Certification Gate]\n" ++
    s!"  • parseSource closure: {parseClosure.length} constants, bad={badParse.length}\n" ++
    s!"  • elabSource closure:  {elabClosure.length} constants, bad={badElab.length}\n" ++
    s!"  • elabSource axioms ({axiomsElab.length}): {axiomsElab} (disallowed={disallowedAxioms})\n" ++
    s!"  • banned opaque callers: {bannedCallers}"
  return (ok, summary)

/-! ## 12–14. Wave 1, Wave 2, and Wave 3 Mathlib Tactics, Surface Syntax, Macros & Decision Procedures -/

def testWave1MathlibTacticsResult : Except String Bool := do
  let src := "
@[simp] theorem iff_self_custom (P : Prop) : P ↔ P :=
  Iff.intro (fun h => h) (fun h => h)

theorem calc_eq_chain (a b c d : Nat) (h1 : a = b) (h2 : b = c) (h3 : c = d) : a = d :=
  calc
    a = b := h1
    _ = c := h2
    _ = d := by exact h3

theorem calc_iff_chain (P Q R : Prop) (h1 : P ↔ Q) (h2 : Q ↔ R) : P ↔ R := by
  calc
    P ↔ Q := h1
    _ ↔ R := h2

theorem calc_order_chain (a b c d : Nat) (h1 : a = b) (h2 : b < c) (h3 : c ≤ d) : a < d := by
  calc
    a = b := h1
    _ < c := h2
    _ ≤ d := h3

theorem rintro_and_swap (P Q : Prop) : P ∧ Q → Q ∧ P := by
  rintro ⟨hp, hq⟩
  exact And.intro hq hp

theorem rintro_nested_and (P Q R : Prop) : P ∧ (Q ∧ R) → R ∧ P := by
  rintro ⟨hp, hq, hr⟩
  exact And.intro hr hp

theorem rcases_or_comm (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq

theorem rcases_rfl_subst (a b : Nat) (P : Nat → Prop) (h : a = b ∧ P a) : P b := by
  rcases h with ⟨rfl, hpa⟩
  exact hpa

theorem obtain_exists_witness (P : Nat → Prop) (h : Exists (fun x => P x ∧ x = 7)) : P 7 := by
  obtain ⟨w, hpw, rfl⟩ := h
  exact hpw

theorem rw_iff_in_goal (P Q R : Prop) (hPQ : P ↔ Q) (hQ : Q ∧ R) : P ∧ R := by
  rw [hPQ]
  exact hQ

theorem rw_iff_symm_in_hyp (P Q : Prop) (hPQ : P ↔ Q) (hP : P) : Q := by
  rw [hPQ] at hP
  exact hP

theorem simp_only_test (P Q : Prop) (hPQ : P ↔ Q) (hQ : Q) : P := by
  simp only [hPQ]
  exact hQ

theorem dsimp_only_beta : (fun (x : Nat) => x) 42 = 42 := by
  dsimp only
  rfl

theorem have_let_infer_test (a : Nat) (h : a = 5) : a = 5 := by
  let x := a
  have hx := h
  exact hx

theorem suffices_by_and_from (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hp : P) : R := by
  suffices hq : Q by
    exact h2 hq
  suffices hp2 : P from h1 hp2
  exact hp

theorem specialize_clear_revert_test (P Q : Nat → Prop) (hAll : ∀ x : Nat, P x → Q x) (a : Nat) (ha : P a) : Q a := by
  specialize hAll a ha
  clear ha
  revert a
  intro b hb
  exact hb

theorem generalize_and_subst_test (a b : Nat) (P : Nat → Prop) (h : b = a) (hp : ∀ z : Nat, a + a = z → P z) : P (b + a) := by
  subst h
  generalize hgen : (a + a) = z
  exact hp z hgen

theorem by_cases_em (P : Prop) : P ∨ ¬ P := by
  by_cases h : P
  · left
    exact h
  · right
    exact h

theorem by_contra_dne (P : Prop) (h : ¬ ¬ P) : P := by
  by_contra hnp
  exact h hnp

theorem use_witness_test : Exists (fun (n : Nat) => n = 10) := by
  use 10
"
  let env ← elabSource src
  let (ixonEnv, cenv) ← compileElabEnvToIxon env
  if !cenv.ungrounded.isEmpty || ixonEnv.consts.isEmpty then
    throw s!"Wave 1 Ixon compilation left {cenv.ungrounded.size} ungrounded constants"
  let expected := [
    "calc_eq_chain", "calc_iff_chain", "calc_order_chain",
    "rintro_and_swap", "rintro_nested_and", "rcases_or_comm",
    "rcases_rfl_subst", "obtain_exists_witness",
    "rw_iff_in_goal", "rw_iff_symm_in_hyp", "simp_only_test", "dsimp_only_beta",
    "have_let_infer_test", "suffices_by_and_from", "specialize_clear_revert_test",
    "generalize_and_subst_test", "by_cases_em", "by_contra_dne", "use_witness_test"
  ]
  for nm in expected do
    if !env.contains (Name.simple nm) then
      throw s!"missing expected Wave 1 declaration '{nm}'"
  return true

def testWave2SurfaceAndMacrosResult : Except String Bool := do
  let src := "
notation:65 lhs \" +++ \" rhs => Nat.add lhs rhs
macro \"double! \" x:term : term => `(Nat.add $x $x)
syntax \"my_rfl_tac\" : tactic
macro_rules
  | `(tactic| my_rfl_tac) => `(tactic| rfl)

def test_notation_and_macro (n : Nat) : Nat :=
  (n +++ 3) +++ (double! n)

theorem test_tactic_macro (n : Nat) : double! n = Nat.add n n := by
  my_rfl_tac

def ExSurfaceProp : Prop :=
  ∃ x : Nat, x = 5

def ExMultiBinderProp : Prop :=
  ∃ (x y : Nat), x = y

def BoundedForallProp : Prop :=
  ∀ x > 0, ∀ y ≤ x, y ≤ x

def BoundedExistsProp : Prop :=
  ∃ n > 0, n = 1

theorem ex_surface_prove : ∃ n : Nat, n = 4 :=
  ⟨4, Eq.refl 4⟩

theorem nested_anon_ctor_and (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R :=
  ⟨hp, hq, hr⟩

theorem nested_anon_ctor_exists : ∃ x : Nat, x = 2 ∧ 2 = x :=
  ⟨2, Eq.refl 2, Eq.refl 2⟩

def incFn : Nat → Nat := (Nat.add · 1)
def addBothFn : Nat → Nat → Nat := (Nat.add · ·)

theorem centered_dot_beta : incFn 5 = 6 := by
  rfl

structure PairNat where
  fst : Nat
  snd : Nat

def updateFst (p : PairNat) (newFst : Nat) : PairNat :=
  { p with fst := newFst }

def sumPairDestruct (p : PairNat) : Nat :=
  let ⟨a, b⟩ := p;
  Nat.add a b

theorem struct_spread_and_destruct_eq :
    sumPairDestruct (updateFst ⟨1, 2⟩ 10) = 12 := by
  rfl

def depIfExample (p : Prop) [Decidable p] : Nat :=
  if h : p then 1 else 0
"
  let env ← elabSource src
  let (ixonEnv, cenv) ← compileElabEnvToIxon env
  if !cenv.ungrounded.isEmpty || ixonEnv.consts.isEmpty then
    throw s!"Wave 1 Ixon compilation left {cenv.ungrounded.size} ungrounded constants"
  let expected := [
    "test_notation_and_macro", "test_tactic_macro",
    "ExSurfaceProp", "ExMultiBinderProp", "BoundedForallProp", "BoundedExistsProp",
    "ex_surface_prove", "nested_anon_ctor_and", "nested_anon_ctor_exists",
    "incFn", "addBothFn", "centered_dot_beta",
    "PairNat", "updateFst", "sumPairDestruct", "struct_spread_and_destruct_eq",
    "depIfExample"
  ]
  for nm in expected do
    if !env.contains (Name.simple nm) then
      throw s!"missing expected Wave 2 declaration '{nm}'"
  return true

/-- Elaborate `src` with the decision oracle on: the environment is seeded with
    `axiom _Ix.decideCert : ∀ (p : Prop), p` first (the `ix elab --decide-oracle` opt-in). -/
def elabSourceWithOracle (src : String) : Except String IxElabEnv :=
  elabSource src "<oracle>" (enableDecisionOracle IxElabEnv.empty)

/-- `r` is an error whose message contains every element of `parts`. -/
def isErrorMentioning {α : Type} (r : Except String α) (parts : List String) : Bool :=
  match r with
  | .ok _    => false
  | .error e => parts.all fun p => (e.splitOn p).length > 1

/-- Sources whose goal a decision procedure accepts but has no proof term for, with the tactic
    name and a piece of the goal that the default error must show. -/
def decisionOracleOnlyCases : List (String × String × String) := [
  ("norm_num", "LT.lt", "theorem norm_num_lt : 2 ^ 5 + 3 < 40 := by\n  norm_num"),
  ("norm_num", "Ne", "theorem norm_num_ne : 7 * 8 ≠ 55 := by\n  norm_num"),
  ("norm_num", "Not", "theorem norm_num_logic : (3 ≤ 3 ∧ 4 < 9) ∧ ¬ (5 < 2) := by\n  norm_num"),
  ("norm_num at h", "evaluates to False", "theorem norm_num_at (h : 2 + 2 = 5) : 1 = 2 := by\n  norm_num at h"),
  ("ring", "Nat.mul", "theorem ring_binomial_sq (x y : Nat) :\n    (x + y) * (x + y) = x * x + 2 * x * y + y * y := by\n  ring"),
  ("ring", "Nat.add", "theorem ring_comm (x y : Nat) : x + y = y + x := by\n  ring"),
  ("omega", "LT.lt", "theorem omega_trans_strict (x y z : Nat) (h1 : x < y) (h2 : y ≤ z) : x < z + 1 := by\n  omega"),
  ("omega", "Eq Nat a b", "theorem omega_antisymm_eq (a b : Nat) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by\n  omega")
]

def testWave3DecisionAndHintsResult : Except String Bool := do
  -- (a) Default mode, goals with a proof term: `rfl` / `assumption` / `contradiction` under
  -- `And` / `Or` close what the procedure accepted. No oracle axiom anywhere.
  let realSrc := "
theorem norm_num_eq : 12 * 12 + 5 = 149 := by
  norm_num

theorem norm_num_and_or : (2 + 2 = 4 ∧ 3 * 3 = 9) ∧ (1 = 2 ∨ 6 = 2 * 3) := by
  norm_num

theorem ring_refl (x y : Nat) : x + y = x + y := by
  ring

theorem omega_hyp (x y : Nat) (h : x ≤ y) : x ≤ y := by
  omega
"
  let realEnv ← elabSource realSrc
  if realEnv.contains decisionCertName then
    throw "default elaboration put '_Ix.decideCert' into the environment"
  let (realIxon, _) ← compileElabEnvToIxon realEnv
  if (realIxon.getAddr? (Ix.Frontend.Name.rehash decisionCertName)).isSome then
    throw "default elaboration emitted '_Ix.decideCert' into the compiled environment"
  let realHints ← generateElabHints realSrc
  let realHinted ← elabSourceWithHints realSrc realHints
  if realHinted.contains decisionCertName then
    throw "default hinted elaboration put '_Ix.decideCert' into the environment"
  let (realHintedIxon, _) ← compileElabEnvToIxon realHinted
  for (addr, _) in realIxon.consts do
    if !realHintedIxon.consts.contains addr then
      throw s!"Hinted Ixon.Env missing content-addressed constant {addr} on the proof-term module"
  -- (b) Default mode, goals without a proof term: an error naming the tactic and the goal.
  for (tacName, goalPart, src) in decisionOracleOnlyCases do
    let r := elabSource src
    unless isErrorMentioning r [s!"'{tacName}' has no proof term for goal", goalPart, "_Ix.decideCert"] do
      match r with
      | .ok _    => throw s!"default elaboration accepted an oracle-only '{tacName}' goal: {src}"
      | .error e => throw s!"default '{tacName}' error does not name the tactic and the goal: {e}"
  -- (c) Oracle on (explicit opt-in): the same goals elaborate, and the environment is marked by
  -- the axiom itself, before and after compilation.
  let src := String.intercalate "\n\n" (decisionOracleOnlyCases.map fun (_, _, s) => s)
  let env ← elabSourceWithOracle src
  unless decisionOracleEnabled env do
    throw "oracle elaboration lost the '_Ix.decideCert' marker"
  let (ixonEnv, cenv) ← compileElabEnvToIxon env
  if !cenv.ungrounded.isEmpty || ixonEnv.consts.isEmpty then
    throw s!"Wave 3 Ixon compilation left {cenv.ungrounded.size} ungrounded constants"
  if (ixonEnv.getAddr? (Ix.Frontend.Name.rehash decisionCertName)).isNone then
    throw "oracle elaboration compiled to an environment without the '_Ix.decideCert' marker"
  -- The opt-in marks the environment even when no tactic needs the oracle.
  let unusedEnv ← elabSourceWithOracle realSrc
  unless decisionOracleEnabled unusedEnv do
    throw "oracle opt-in is not visible in an environment that did not need it"
  -- (d) Hints made with the oracle replay with the oracle and are refused without it.
  let oracleInit := enableDecisionOracle IxElabEnv.empty
  let hints ← generateElabHints src "<oracle>" oracleInit
  let hintedEnv ← elabSourceWithHints src hints "<oracle>" oracleInit
  let (hintedIxon, _) ← compileElabEnvToIxon hintedEnv
  for (addr, _) in ixonEnv.consts do
    if !hintedIxon.consts.contains addr then
      throw s!"Hinted Ixon.Env missing content-addressed constant {addr} on tactic module"
  unless isErrorMentioning (elabSourceWithHints src hints) ["_Ix.decideCert", "off by default"] do
    throw "default hinted elaboration accepted a hint that uses the decision oracle"
  -- (e) A constant of that name with another type does not switch the oracle on.
  let wrongType := "axiom _Ix.decideCert : Nat\n\ntheorem norm_num_lt : 2 ^ 5 + 3 < 40 := by\n  norm_num"
  unless isErrorMentioning (elabSource wrongType) ["'norm_num' has no proof term for goal"] do
    throw "a constant named '_Ix.decideCert' of another type enabled the decision oracle"
  -- (f) What the procedures refuse stays refused, oracle or not.
  for (label, bad) in [
      ("norm_num accepted a false equality 2 + 2 = 5",
        "theorem bad_norm : 2 + 2 = 5 := by norm_num"),
      ("ring accepted a non-identity x + y = x + 2 * y",
        "theorem bad_ring (x y : Nat) : x + y = x + 2 * y := by ring"),
      ("omega accepted a satisfiable counterexample x ≤ y ⊢ y < x",
        "theorem bad_omega (x y : Nat) (h : x ≤ y) : y < x := by omega")] do
    if (elabSource bad).isOk then throw label
    if (elabSourceWithOracle bad).isOk then throw s!"with the oracle on, {label}"
  -- (g) The `ix elab` builders: the default one refuses an oracle-only goal, and the opt-in one
  -- (`--decide-oracle`) returns an environment that carries the marker.
  let cliSrc := "theorem norm_num_lt : 2 ^ 5 + 3 < 40 := by\n  norm_num"
  for kind in [Ixon.ElabOutputKind.ixonEnv, Ixon.ElabOutputKind.singleConst] do
    unless isErrorMentioning (Ix.Cli.ElabCmd.buildElabArtifacts cliSrc "<cli>" kind true false false false)
        ["'norm_num' has no proof term for goal"] do
      throw s!"ElabCmd: default buildElabArtifacts accepted an oracle-only goal for kind={repr kind}"
  let (_, oracleIxon) ← Ix.Cli.ElabCmd.buildOracleEnv cliSrc "<cli-oracle>" true
  if (oracleIxon.getAddr? (Ix.Frontend.Name.rehash decisionCertName)).isNone then
    throw "ElabCmd: buildOracleEnv returned an environment without the '_Ix.decideCert' marker"
  return true

def testWave1MathlibTactics : Bool :=
  match testWave1MathlibTacticsResult with
  | .ok b => b
  | .error _ => false

def testWave2SurfaceAndMacros : Bool :=
  match testWave2SurfaceAndMacrosResult with
  | .ok b => b
  | .error _ => false

def testWave3DecisionAndHints : Bool :=
  match testWave3DecisionAndHintsResult with
  | .ok b => b
  | .error _ => false

/-! ## 15. Tracks A-C (`Format` Round-Trip, Multi-Module DAG & `.ixe` Hydration, Certified Compiler Bridge) -/

def testTracksABCDResult : Except String Bool := do
  let origSrc := "
structure BoxNat : Type where
  val : Nat

def unbox (b : BoxNat) : Nat :=
  BoxNat.val b

theorem unbox_mk (n : Nat) : Eq (unbox (BoxNat.mk n)) n := by
  rfl
"
  let (origStx, _) ← parseSource origSrc
  let formatted := formatModule origStx
  let (reparsedStx, _) ← parseSource formatted
  let envOrig ← elabModuleSyntax origStx
  let envReparsed ← elabModuleSyntax reparsedStx
  let (ixonOrig, _) ← compileElabEnvToIxon envOrig
  let (ixonReparsed, _) ← compileElabEnvToIxon envReparsed
  for (addr, _) in ixonOrig.consts do
    if !ixonReparsed.consts.contains addr then
      throw s!"Track A formatModule round-trip lost content-addressed constant {addr}\nFormatted:\n{formatted}"

  let baseSrc := "def f (x : Nat) : Nat := x"
  let leftSrc := "def f (x : Nat) : Nat := Nat.add x 1\ndef caller : Nat := f 5"
  let rightSrc := "def f (x : Nat) : Nat := Nat.add x 2"
  let outcome ← mergeSource3 baseSrc leftSrc rightSrc
  let renderedMerge := formatMergeOutcome outcome
  if (renderedMerge.splitOn "f.#merge._1").length < 2 then
    throw s!"Track A formatMergeOutcome did not contain f.#merge._1:\n{renderedMerge}"
  if (renderedMerge.splitOn "#merge").length < 2 then
    throw s!"Track A formatMergeOutcome did not contain #merge block:\n{renderedMerge}"

  let modASrc := "
structure PairNat : Type where
  fst : Nat
  snd : Nat

def sumPair (p : PairNat) : Nat :=
  Nat.add (PairNat.fst p) (PairNat.snd p)

infixl:65 \" <+> \" => Nat.add
"
  let modBSrc := "
import ModA

def makeAndSum (a b : Nat) : Nat :=
  sumPair (PairNat.mk (a <+> 1) b)

theorem makeAndSum_eq : Eq (makeAndSum 2 3) 6 := by
  rfl
"
  let (dagEnv, _) ← elabModuleDAG [
    (Name.simple "ModB", modBSrc),
    (Name.simple "ModA", modASrc)
  ]
  if !dagEnv.contains (Name.simple "makeAndSum_eq") then
    throw "Track B elabModuleDAG missing 'makeAndSum_eq'"

  let cycRes := elabModuleDAG [
    (Name.simple "ModX", "import ModY\ndef x : Nat := 1"),
    (Name.simple "ModY", "import ModX\ndef y : Nat := 2")
  ]
  if cycRes.isOk then
    throw "Track B elabModuleDAG failed to reject cyclic module imports"

  let (_, _, ixonA, _) ← compileSourceToIxon modASrc
  let hydratedEnv := IxElabEnv.ofIxonEnv ixonA
  if !hydratedEnv.structTable.contains (Name.simple "PairNat") then
    throw "Track B IxElabEnv.ofIxonEnv failed to reconstruct PairNat in structTable"
  let (stxDownstream, _) ← parseSource "def useHydrated (p : PairNat) : Nat := sumPair { p with fst := 10 }"
  let envDownstream ← elabModuleSyntax stxDownstream hydratedEnv
  if !envDownstream.contains (Name.simple "useHydrated") then
    throw "Track B downstream module failed to elaborate against hydrated Ixon.Env"

  let (_, _, certIxe, certFailures) ← compileSourceCertified origSrc
  if !certFailures.isEmpty then
    throw s!"Track C compileSourceCertified had {certFailures.toMap.size} failures"
  if certIxe.consts.isEmpty then
    throw "Track C compileSourceCertified produced 0 Ixon constants"

  let (_, _, dagCertIxe, dagCertFailures) ← compileModuleDAGCertified [
    (Name.simple "ModB", modBSrc),
    (Name.simple "ModA", modASrc)
  ]
  if !dagCertFailures.isEmpty then
    throw s!"Track C compileModuleDAGCertified had {dagCertFailures.toMap.size} failures"
  if dagCertIxe.consts.isEmpty then
    throw "Track C compileModuleDAGCertified produced 0 Ixon constants"
  return true

def testTracksABCD : Bool :=
  match testTracksABCDResult with
  | .ok b => b
  | .error _ => false

/-! ## 16. Phase 9.1 Regression (`N-3`): 256-Bit BN254 Prime Hex & Binary Literals + `Sym.ofNat` -/

def bn254PrimeNat : Nat :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

def testN3LargeLiteralsResult : Except String Bool := do
  -- Exact decimal formatting via `Sym.ofNat` for 77-digit 256-bit BN254 base-field prime p (no fuel-20 truncation!)
  let formatted := Sym.toString (Sym.ofNat bn254PrimeNat)
  let expectedDec := "21888242871839275222246405745257275088696311157297823662689037894645226208583"
  if formatted != expectedDec then
    throw s!"N-3 Sym.ofNat truncated BN254 prime: got '{formatted}', expected '{expectedDec}'"
  let src := s!"
    def bn254Hex : Nat := 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
    def bn254Dec : Nat := {expectedDec}
    def pow200Bin : Nat := 0b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    def pow200Dec : Nat := 1606938044258990275541962092341162602522202993782792835301376
    theorem bn254_exact : Eq bn254Hex bn254Dec := by rfl
    theorem bin200_exact : Eq pow200Bin pow200Dec := by rfl
  "
  let (stx, _) ← parseSource src "<n3.ix>"
  let envMon ← elabModuleSyntax stx IxElabEnv.empty true
  let envPure ← elabModuleSyntaxCorePure stx IxElabEnv.empty true
  let checkLit (label : String) (env : IxElabEnv) (nm : String) (want : Nat) : Except String Unit :=
    match env.find? (Name.simple nm) with
    | some (.defnInfo dv) =>
      match dv.value with
      | .lit (.natVal n) _ =>
        if n != want then throw s!"N-3 {label} {nm}: got {n}, expected {want}" else pure ()
      | _ => throw s!"N-3 {label} {nm}: expected natVal literal"
    | _ => throw s!"N-3 {label} {nm}: missing declaration"
  checkLit "monadic" envMon "bn254Hex" bn254PrimeNat
  checkLit "CorePure" envPure "bn254Hex" bn254PrimeNat
  checkLit "monadic" envMon "pow200Bin" (2 ^ 200)
  checkLit "CorePure" envPure "pow200Bin" (2 ^ 200)
  if !envMon.contains (Name.simple "bn254_exact") || !envPure.contains (Name.simple "bn254_exact") then
    throw "N-3 bn254_exact theorem missing"
  if !envMon.contains (Name.simple "bin200_exact") || !envPure.contains (Name.simple "bin200_exact") then
    throw "N-3 bin200_exact theorem missing"
  return true

def testN3LargeLiterals : Bool :=
  match testN3LargeLiteralsResult with
  | .ok b => b
  | .error _ => false

/-! ## 17. Phase 9.1 Regression: `CorePure` & Monadic Soundness (Unassigned `.mvar` Refusal) -/

def testCorePureSoundnessResult : Except String Bool := do
  let bogusCases : List (String × String) := [
    ("tacticDone false proof", "theorem bogus : False := by done"),
    ("wildcard false proof", "theorem bogus : False := _"),
    ("wildcard def body", "def bad : Nat := _"),
    ("wildcard axiom type", "axiom bad : _"),
    ("wildcard inductive type", "inductive Bad : _ | mk : Bad"),
    ("wildcard structure field", "structure Bad : Type where x : _"),
    ("tactic intro without closing", "theorem bogus2 (P : Prop) : False := by intro; done")
  ]
  for (label, src) in bogusCases do
    let (stx, _) ← parseSource src s!"<{label}>"
    match elabModuleSyntaxCorePure stx IxElabEnv.empty true with
    | .ok _ => throw s!"CorePure SOUNDNESS BUG: accepted '{label}' ({src})"
    | .error _ => pure ()
    match elabModuleSyntax stx IxElabEnv.empty true with
    | .ok _ => throw s!"Monadic SOUNDNESS BUG: accepted '{label}' ({src})"
    | .error _ => pure ()
  return true

def testCorePureSoundness : Bool :=
  match testCorePureSoundnessResult with
  | .ok b => b
  | .error _ => false

/-! ## 18. Phase 9.1 Regression: `CorePure` & Monadic Safety Modifier Preservation & Refusal -/

def testSafetyModifiersResult : Except String Bool := do
  let validSrc := "
    unsafe def uDef : Nat := 1
    partial def pDef : Nat := 2
    unsafe opaque uOpaq : Nat := 3
    unsafe axiom uAx : Prop
    unsafe inductive UInd : Type | mk : UInd
  "
  let (stx, _) ← parseSource validSrc "<safety.ix>"
  let envMon ← elabModuleSyntax stx IxElabEnv.empty true
  let envPure ← elabModuleSyntaxCorePure stx IxElabEnv.empty true
  for (label, env) in [("monadic", envMon), ("CorePure", envPure)] do
    match env.find? (Name.simple "uDef") with
    | some (.defnInfo dv) =>
      if dv.safety != .unsafe then throw s!"{label}: unsafe def downgraded to {repr dv.safety}"
    | _ => throw s!"{label}: missing uDef"
    match env.find? (Name.simple "pDef") with
    | some (.defnInfo dv) =>
      if dv.safety != .partial then throw s!"{label}: partial def downgraded to {repr dv.safety}"
    | _ => throw s!"{label}: missing pDef"
    match env.find? (Name.simple "uOpaq") with
    | some (.opaqueInfo ov) =>
      if !ov.isUnsafe then throw s!"{label}: unsafe opaque downgraded to isUnsafe=false"
    | _ => throw s!"{label}: missing uOpaq"
    match env.find? (Name.simple "uAx") with
    | some (.axiomInfo av) =>
      if !av.isUnsafe then throw s!"{label}: unsafe axiom downgraded to isUnsafe=false"
    | _ => throw s!"{label}: missing uAx"
    match env.find? (Name.simple "UInd") with
    | some (.inductInfo iv) =>
      if !iv.isUnsafe then throw s!"{label}: unsafe inductive downgraded to isUnsafe=false"
    | _ => throw s!"{label}: missing UInd"

  let invalidCases : List (String × String) := [
    ("unsafe theorem", "unsafe theorem badU : Eq 0 0 := Eq.refl 0"),
    ("partial theorem", "partial theorem badP : Eq 0 0 := Eq.refl 0"),
    ("partial axiom", "partial axiom badAx : Prop"),
    ("partial opaque", "partial opaque badOp : Nat := 0"),
    ("partial inductive", "partial inductive BadInd : Type | mk : BadInd"),
    ("partial structure", "partial structure BadStruct : Type where x : Nat")
  ]
  for (label, src) in invalidCases do
    let (s, _) ← parseSource src s!"<{label}>"
    if (elabModuleSyntaxCorePure s IxElabEnv.empty true).isOk then
      throw s!"CorePure accepted invalid modifier '{label}'"
    if (elabModuleSyntax s IxElabEnv.empty true).isOk then
      throw s!"Monadic elab accepted invalid modifier '{label}'"
  return true

def testSafetyModifiers : Bool :=
  match testSafetyModifiersResult with
  | .ok b => b
  | .error _ => false

/-! ## 19. Phase 9.1 Regression (`E3`): Canonical Wire Codec & Injectivity Proofs -/

private def bytesToWireList (bs : List Nat) : Ix.Frontend.Circuit.Wire.ByteList :=
  bs.foldr Ix.Frontend.Circuit.Wire.ByteList.cons Ix.Frontend.Circuit.Wire.ByteList.nil

/-- Compile-time references asserting the 4 wire injectivity/canonicality theorems typecheck. -/
theorem test_wire_injectivity_linked :
    (∀ n₁ n₂, encodeVarNat n₁ .nil = encodeVarNat n₂ .nil → n₁ = n₂) ∧
    (∀ s₁ s₂, Stx.WellFormed s₁ → Stx.WellFormed s₂ →
      encodeSyntaxAcc s₁ .nil = encodeSyntaxAcc s₂ .nil → Stx.stripInfo s₁ = Stx.stripInfo s₂) ∧
    (∀ e₁ e₂ bs, encodeAlphaEnv? e₁ = some bs → encodeAlphaEnv? e₂ = some bs →
      (envSortedConsts e₁).map constantInfoAlphaCanon =
        (envSortedConsts e₂).map constantInfoAlphaCanon) :=
  ⟨fun _ _ h => encodeVarNat_injective h,
   fun _ _ h1 h2 h => encodeSyntaxAcc_injective h1 h2 h,
   fun e₁ e₂ bs h1 h2 => encodeAlphaEnv?_injective e₁ e₂ bs h1 h2⟩

def testE3WireCodecResult : Except String Bool := do
  -- 1. Arbitrary-precision `encodeVarNat` / `decodeVarNat` round-trip (including ≥ 2^119 and 256-bit BN254 prime)
  for n in [0, 1, 127, 128, 16384, 2 ^ 119, 2 ^ 120 + 7, bn254PrimeNat, 2 ^ 300 + 12345] do
    let enc := encodeVarNat n .nil
    let dec := decodeVarNat enc
    if !dec.ok || dec.val != n || dec.rest != .nil then
      throw s!"E3 encodeVarNat/decodeVarNat round-trip failed for n={n}"

  -- 2. Strict refusal of non-canonical overlong LEB128 and non-byte (> 255) entries
  let badVarNats : List (String × List Nat) := [
    ("overlong 0 ([0x80, 0x00])", [0x80, 0x00]),
    ("overlong 1 ([0x81, 0x00])", [0x81, 0x00]),
    ("overlong 3-byte ([0x81, 0x80, 0x00])", [0x81, 0x80, 0x00]),
    ("truncated ([0x80])", [0x80]),
    ("empty ([])", []),
    ("byte >= 256 ([256])", [256])
  ]
  for (label, raw) in badVarNats do
    let dec := decodeVarNat (bytesToWireList raw)
    if dec.ok then
      throw s!"E3 decodeVarNat accepted invalid encoding '{label}' -> {dec.val}"

  -- 3. Strict RFC 3629 UTF-8 refusal in `decodeSym` (len-prefixed)
  let badUtf8Payloads : List (String × List Nat) := [
    ("stray continuation 0x80", [0x80]),
    ("overlong 2-byte '/' (0xC0 0xAF)", [0xC0, 0xAF]),
    ("overlong 3-byte (0xE0 0x80 0xAF)", [0xE0, 0x80, 0xAF]),
    ("UTF-16 surrogate U+D800 (0xED 0xA0 0x80)", [0xED, 0xA0, 0x80]),
    ("codepoint > U+10FFFF (0xF4 0x90 0x80 0x80)", [0xF4, 0x90, 0x80, 0x80]),
    ("truncated 2-byte lead (0xC2)", [0xC2]),
    ("invalid lead 0xFE", [0xFE])
  ]
  for (label, payload) in badUtf8Payloads do
    let stream := encodeVarNat payload.length (bytesToWireList payload)
    let dec := decodeSym stream
    if dec.ok then
      throw s!"E3 decodeSym accepted invalid UTF-8 '{label}'"

  -- Valid multi-byte UTF-8 ("∀α→ℕ😀") must round-trip cleanly
  let utf8Sym := Sym.ofString "∀α→ℕ"
  let utf8Dec := decodeSym (encodeSymAcc utf8Sym .nil)
  if !utf8Dec.ok || utf8Dec.val != utf8Sym || utf8Dec.rest != .nil then
    throw "E3 decodeSym failed to round-trip valid UTF-8 '∀α→ℕ'"

  -- 4. Fail-closed refusal of `DataValue.ofSyntax` (never silently collapsed)
  let dv1 : Ix.DataValue := .ofSyntax (.atom .none "alpha")
  let dv2 : Ix.DataValue := .ofSyntax (.atom .none "beta")
  if (encodeDataValueAcc? dv1 .nil).isSome || (encodeDataValueAcc? dv2 .nil).isSome then
    throw "E3 encodeDataValueAcc? must fail closed (none) on DataValue.ofSyntax!"

  -- 5. `Stx` encode/decode round-trip
  let (stx, _) ← parseSource "def f (x : Nat) : Nat := x" "<e3.ix>"
  let stxBytes := encodeSyntaxAcc stx .nil
  match decodeSyntax stxBytes with
  | none => throw "E3 decodeSyntax returned none on valid encoded Stx"
  | some stx' =>
    if encodeSyntaxAcc stx' .nil != stxBytes then
      throw "E3 decodeSyntax round-trip mismatch"
  return true

def testE3WireCodec : Bool :=
  match testE3WireCodecResult with
  | .ok b => b
  | .error _ => false

/-! ## 20. Phase 9.1 Regression (`E7`): Unified Canonical Hashes (`hashSyntax` & `hashIxonEnv`) -/

def testE7UnifiedHashesResult : Except String Bool := do
  let src := "
    structure Pair : Type where
      a : Nat
      b : Nat
    def swap (p : Pair) : Pair := Pair.mk p.b p.a
  "
  let (stx, _, ixonEnv, _) ← compileSourceToIxon src "<e7.ix>"
  let hFrontend := Ix.Frontend.hashSyntax stx
  let hWire := Ix.Frontend.Circuit.Wire.hashSyntaxHost stx
  let hMerge := Ix.Frontend.hashSyntaxPure 256 stx
  if hFrontend != hWire then
    throw s!"E7 hashSyntax != hashSyntaxHost: {hFrontend} vs {hWire}"
  if hFrontend != hMerge then
    throw s!"E7 hashSyntax != Merge.hashSyntaxPure: {hFrontend} vs {hMerge}"
  let hEnv ← Ix.Frontend.hashIxonEnv ixonEnv
  match IxVM.ClaimHarness.envCanonicalTree ixonEnv with
  | none => throw "E7 envCanonicalTree returned none on non-empty Ixon.Env"
  | some tree =>
    if hEnv != tree.root then
      throw s!"E7 hashIxonEnv != envCanonicalTree.root: {hEnv} vs {tree.root}"
  return true

def testE7UnifiedHashes : Bool :=
  match testE7UnifiedHashesResult with
  | .ok b => b
  | .error _ => false

/-! ## 21. Phase 9.1 Regression (`E2`): Fail-Closed Circuit Entrypoints & Host Verifier -/

private def realHashByteListWords (bs : Ix.Frontend.Circuit.Wire.ByteList) : DigestWords :=
  digestWordsOfAddress (hashByteListHost bs)

private def byteArrayToWireList (ba : ByteArray) : Ix.Frontend.Circuit.Wire.ByteList :=
  ba.data.toList.foldr (fun b acc => Ix.Frontend.Circuit.Wire.ByteList.cons b.toNat acc)
    Ix.Frontend.Circuit.Wire.ByteList.nil

def testE2FailClosedResult : Except String Bool := do
  let src := "def idType (x : Type) : Type := x"
  let srcBytes := byteArrayToWireList src.toUTF8
  let srcAddr := hashByteListHost srcBytes
  let (stx, _) ← parseSource src "<e2.ix>"
  let stxBytes := encodeSyntaxAcc stx .nil
  let stxAddr := hashByteListHost stxBytes
  let envNoPre ← elabModuleSyntaxCorePure stx IxElabEnv.empty false
  let envPre ← elabModuleSyntaxCorePure stx IxElabEnv.empty true
  let outNoPre := hashByteListHost (encodeAlphaEnv envNoPre)
  let outPre := hashByteListHost (encodeAlphaEnv envPre)
  let expPre := hashExportsHost envPre
  let dummyAddr := Address.blake3Pure "dummy".toUTF8
  let zeroAddr : Address := ⟨ByteArray.mk (Array.replicate 32 0)⟩

  -- 1. `verifyParseWith` positive + fail-closed negative matrix
  let validParseClaim : Ixon.ElabClaim := {
    kind := .parseOnly, seedPrelude := false, sourceAddr := srcAddr, outputAddr := stxAddr
  }
  if verifyParseWith realHashByteListWords (byteArrayToWireList (Ixon.ElabClaim.ser validParseClaim)) srcBytes != 1 then
    throw "E2 verifyParseWith rejected valid parseOnly claim"
  let badParseClaims : List (String × Ixon.ElabClaim) := [
    ("seedPrelude=true", { validParseClaim with seedPrelude := true }),
    ("hasImports=true", { validParseClaim with importsAddr := some dummyAddr }),
    ("hasSyntax=true", { validParseClaim with syntaxAddr := some stxAddr }),
    ("hasExports=true", { validParseClaim with exportsAddr := some expPre }),
    ("kind=alphaEnv", { validParseClaim with kind := .alphaEnv }),
    ("wrong outputAddr", { validParseClaim with outputAddr := dummyAddr })
  ]
  for (label, c) in badParseClaims do
    if verifyParseWith realHashByteListWords (byteArrayToWireList (Ixon.ElabClaim.ser c)) srcBytes != 0 then
      throw s!"E2 verifyParseWith FAILED TO REJECT '{label}'"

  -- 2. `verifyElabWith` positive (kind=0 & kind=1 with/without syntax/exports) + fail-closed negative matrix
  if verifyElabWith realHashByteListWords (byteArrayToWireList (Ixon.ElabClaim.ser validParseClaim)) srcBytes != 1 then
    throw "E2 verifyElabWith rejected valid kind=0 parseOnly claim"
  let validElabClaim : Ixon.ElabClaim := {
    kind := .alphaEnv, seedPrelude := true, sourceAddr := srcAddr, outputAddr := outPre,
    syntaxAddr := some stxAddr, exportsAddr := some expPre
  }
  if verifyElabWith realHashByteListWords (byteArrayToWireList (Ixon.ElabClaim.ser validElabClaim)) srcBytes != 1 then
    throw "E2 verifyElabWith rejected valid kind=1 alphaEnv claim with syntaxAddr & exportsAddr"
  let validElabNoPre : Ixon.ElabClaim := {
    kind := .alphaEnv, seedPrelude := false, sourceAddr := srcAddr, outputAddr := outNoPre
  }
  if verifyElabWith realHashByteListWords (byteArrayToWireList (Ixon.ElabClaim.ser validElabNoPre)) srcBytes != 1 then
    throw "E2 verifyElabWith rejected valid kind=1 seedPrelude=false claim"
  let badElabClaims : List (String × Ixon.ElabClaim) := [
    ("hasImports=true", { validElabClaim with importsAddr := some dummyAddr }),
    ("kind=0 with seedPrelude=true", { validParseClaim with seedPrelude := true }),
    ("kind=0 with hasSyntax=true", { validParseClaim with syntaxAddr := some stxAddr }),
    ("kind=0 with hasExports=true", { validParseClaim with exportsAddr := some expPre }),
    ("kind=ixonEnv (unsupported)", { validElabClaim with kind := .ixonEnv }),
    ("tampered syntaxAddr", { validElabClaim with syntaxAddr := some dummyAddr }),
    ("tampered exportsAddr", { validElabClaim with exportsAddr := some dummyAddr })
  ]
  for (label, c) in badElabClaims do
    if verifyElabWith realHashByteListWords (byteArrayToWireList (Ixon.ElabClaim.ser c)) srcBytes != 0 then
      throw s!"E2 verifyElabWith FAILED TO REJECT '{label}'"

  -- 3. `verifyElabStxWith` positive + fail-closed negative matrix
  let validStxClaim : Ixon.ElabClaim := {
    kind := .alphaEnv, seedPrelude := true, sourceAddr := zeroAddr, outputAddr := outPre,
    syntaxAddr := some stxAddr, exportsAddr := some expPre
  }
  if verifyElabStxWith realHashByteListWords (byteArrayToWireList (Ixon.ElabClaim.ser validStxClaim)) stxBytes != 1 then
    throw "E2 verifyElabStxWith rejected valid compositional claim"
  let badStxClaims : List (String × Ixon.ElabClaim) := [
    ("non-zero sourceAddr", { validStxClaim with sourceAddr := srcAddr }),
    ("hasImports=true", { validStxClaim with importsAddr := some dummyAddr }),
    ("hasSyntax=false", { validStxClaim with syntaxAddr := none }),
    ("kind=parseOnly", { validStxClaim with kind := .parseOnly }),
    ("tampered exportsAddr", { validStxClaim with exportsAddr := some dummyAddr })
  ]
  for (label, c) in badStxClaims do
    if verifyElabStxWith realHashByteListWords (byteArrayToWireList (Ixon.ElabClaim.ser c)) stxBytes != 0 then
      throw s!"E2 verifyElabStxWith FAILED TO REJECT '{label}'"

  -- 4. `verifyElabClaimPure` fails closed on `importsAddr` and `exportsAddr`
  let (hostClaim, _, _, _) ← mkElabClaimFromSource src "<e2-host.ix>"
  let okHost ← verifyElabClaimPure hostClaim src "<e2-host.ix>"
  if !okHost then
    throw "E2 verifyElabClaimPure rejected valid host claim"
  let badImpHost ← verifyElabClaimPure { hostClaim with importsAddr := some dummyAddr } src "<e2-host.ix>"
  if badImpHost then
    throw "E2 verifyElabClaimPure FAILED TO REJECT importsAddr"
  let badExpHost ← verifyElabClaimPure { hostClaim with exportsAddr := some dummyAddr } src "<e2-host.ix>"
  if badExpHost then
    throw "E2 verifyElabClaimPure FAILED TO REJECT exportsAddr"
  return true

def testE2FailClosed : Bool :=
  match testE2FailClosedResult with
  | .ok b => b
  | .error _ => false

/-! ## 22. Phase 9.1 Regression: `CorePure`-vs-Monadic Elaboration Agreement -/

def testCorePureMonadicParityResult : Except String Bool := do
  let modules : List (String × String × Bool) := [
    ("FrontendPair", "
      structure Pair : Type where
        fst : Nat
        snd : Nat
      def mkP (a b : Nat) : Pair := Pair.mk a b
      def getFst (p : Pair) : Nat := Pair.fst p
      theorem fst_mk (a b : Nat) : Eq (getFst (mkP a b)) a := by rfl
    ", true),
    ("MutualAndRec", "
      inductive Even : Type
        | zero : Even
        | succOdd : Odd → Even
      inductive Odd : Type
        | succEven : Even → Odd
      def addN (n m : Nat) : Nat
        | 0 => m
        | Nat.succ k => Nat.succ (addN k m)
      theorem addN_two : Eq (addN 2 3) 5 := by rfl
    ", true),
    ("NoPrelude", "
      inductive UnitT : Type | mk : UnitT
      def idU (u : UnitT) : UnitT := u
    ", false)
  ]
  for (label, src, seedPre) in modules do
    let (stx, _) ← parseSource src s!"<{label}>"
    let envMon ← elabModuleSyntax stx IxElabEnv.empty seedPre
    let envPure ← elabModuleSyntaxCorePure stx IxElabEnv.empty seedPre
    let hAlphaMon := hashAlphaEnvHost envMon
    let hAlphaPure := hashAlphaEnvHost envPure
    if hAlphaMon != hAlphaPure then
      throw s!"CorePure/monadic alphaEnv mismatch on '{label}': {hAlphaMon} vs {hAlphaPure}"
    let hExpMon := hashExportsHost envMon
    let hExpPure := hashExportsHost envPure
    if hExpMon != hExpPure then
      throw s!"CorePure/monadic exports mismatch on '{label}': {hExpMon} vs {hExpPure}"
  return true

def testCorePureMonadicParity : Bool :=
  match testCorePureMonadicParityResult with
  | .ok b => b
  | .error _ => false

/-- Test 23 (Phase 9.3): Self-contained E12-lite first-order `Ix.ConstantInfo -> Ixon.Constant`
    v5 serializer byte-for-byte parity with `Ixon.serConstant`, canonical `AssumptionTree`
    Merkle root agreement with `IxVM.ClaimHarness.envCanonicalTree`, fail-closed
    `verifyElabIxonLite`/`verifyElabSingleConstLite`, and `Ix.Cli.ElabCmd` round-trip. -/
def testE12LiteAndElabCmdResult : Except String Bool := do
  -- 1. Exact byte-for-byte parity on `theorem propId (P : Prop) (h : P) : P := h`
  let propSrc := Ixon.BoundedStatementElab.propIdSource
  let (propStx, _) ← parseSource propSrc "<propId>"
  let propEnv ← elabModuleSyntaxCorePure propStx IxElabEnv.empty false
  let propLite ← Ix.Frontend.Circuit.IxonLite.compileClosedEnvLite propEnv
  let some (propAddrDig, propWire) := propLite.consts.head?
    | throw "E12-lite: expected propId constant"
  let propBytes := byteListToByteArray propWire
  let expectedPropBytes := Ixon.serConstant Ixon.BoundedStatementElab.propIdConstantBase
  if propBytes != expectedPropBytes then
    throw s!"E12-lite: propId bytes mismatch ({propBytes.size} B vs {expectedPropBytes.size} B)"
  let decProp ← Ixon.deConstantExact propBytes
  if Ixon.serConstant decProp != propBytes then
    throw "E12-lite: propId deConstantExact round-trip failed"
  let propAddr := Ix.Frontend.Circuit.IxonLite.addressOfDigestWords propAddrDig
  if Address.blake3Pure propBytes != propAddr then
    throw "E12-lite: propId address mismatch"
  let some propRootDig := Ix.Frontend.Circuit.IxonLite.canonicalMerkleRoot propLite.claimable
    | throw "E12-lite: canonicalMerkleRoot returned none for propId"
  let some expectedPropRoot := Ix.Merkle.merkleRootCanonical #[propAddr]
    | throw "E12-lite: merkleRootCanonical returned none"
  if Ix.Frontend.Circuit.IxonLite.addressOfDigestWords propRootDig != expectedPropRoot then
    throw "E12-lite: propId canonical Merkle root mismatch"
  -- Verify `verifyElabSingleConstLite` and `verifyElabIxonLite` positive + negative controls
  let srcWire := byteListOfByteArray propSrc.toUTF8
  let singleClaim : Ixon.ElabClaim := {
    kind := .singleConst, seedPrelude := false,
    sourceAddr := Address.blake3Pure propSrc.toUTF8, outputAddr := propAddr
  }
  if Ix.Frontend.Circuit.IxonLite.verifyElabSingleConstLite
      (byteListOfByteArray (Ixon.ElabClaim.ser singleClaim)) srcWire != 1 then
    throw "E12-lite: verifyElabSingleConstLite rejected valid propId claim"
  let badSingleClaim := { singleClaim with outputAddr := Address.blake3Pure "tampered".toUTF8 }
  if Ix.Frontend.Circuit.IxonLite.verifyElabSingleConstLite
      (byteListOfByteArray (Ixon.ElabClaim.ser badSingleClaim)) srcWire != 0 then
    throw "E12-lite: verifyElabSingleConstLite accepted tampered outputAddr"
  let ixonClaim : Ixon.ElabClaim := {
    kind := .ixonEnv, seedPrelude := false,
    sourceAddr := Address.blake3Pure propSrc.toUTF8,
    outputAddr := expectedPropRoot,
    syntaxAddr := some (hashSyntax propStx)
  }
  if Ix.Frontend.Circuit.IxonLite.verifyElabIxonLite
      (byteListOfByteArray (Ixon.ElabClaim.ser ixonClaim)) srcWire != 1 then
    throw "E12-lite: verifyElabIxonLite rejected valid propId ixonEnv claim"
  let badIxonClaim := { ixonClaim with outputAddr := Address.blake3Pure "bad-root".toUTF8 }
  if Ix.Frontend.Circuit.IxonLite.verifyElabIxonLite
      (byteListOfByteArray (Ixon.ElabClaim.ser badIxonClaim)) srcWire != 0 then
    throw "E12-lite: verifyElabIxonLite accepted tampered root"

  -- 2. Closed inductive + recursor + axiom + definition module (`MyBool`, `idType`, `notB`)
  let closedMod := "
    axiom SeedP : Prop
    inductive MyBool : Type
      | ff : MyBool
      | tt : MyBool
    def notB (b : MyBool) : MyBool :=
      match b with
      | MyBool.ff => MyBool.tt
      | MyBool.tt => MyBool.ff
    def idType (x : Type) : Type := x
  "
  let (modStx, _) ← parseSource closedMod "<closedMod>"
  let modEnv ← elabModuleSyntaxCorePure modStx IxElabEnv.empty false
  let modLite ← Ix.Frontend.Circuit.IxonLite.compileClosedEnvLite modEnv
  if modLite.consts.isEmpty then
    throw "E12-lite: closed module produced 0 constants"
  -- Every constant must decode cleanly with `Ixon.deConstantExact`, round-trip, and build a valid `Ixon.Env`
  let mut decodedEnv : Ixon.Env := default
  for (aDig, cWire) in modLite.consts do
    let cBytes := byteListToByteArray cWire
    let a := Ix.Frontend.Circuit.IxonLite.addressOfDigestWords aDig
    if Address.blake3Pure cBytes != a then
      throw "E12-lite: constant hash mismatch in closed module"
    let dec ← Ixon.deConstantExact cBytes
    if Ixon.serConstant dec != cBytes then
      throw "E12-lite: deConstantExact round-trip mismatch in closed module"
    decodedEnv := decodedEnv.storeConst a dec
  let some liteRootDig := Ix.Frontend.Circuit.IxonLite.canonicalMerkleRoot modLite.claimable
    | throw "E12-lite: closed module Merkle root none"
  let some harnessTree := IxVM.ClaimHarness.envCanonicalTree decodedEnv
    | throw "E12-lite: envCanonicalTree returned none on decoded closed module"
  if Ix.Frontend.Circuit.IxonLite.addressOfDigestWords liteRootDig != harnessTree.root then
    throw "E12-lite: closed module Merkle root disagrees with IxVM.ClaimHarness.envCanonicalTree"
  -- Check `verifyElabIxonLite` on the closed inductive module
  let modClaim : Ixon.ElabClaim := {
    kind := .ixonEnv, seedPrelude := false,
    sourceAddr := Address.blake3Pure closedMod.toUTF8,
    outputAddr := harnessTree.root,
    syntaxAddr := some (hashSyntax modStx),
    exportsAddr := some (hashExportsHost modEnv)
  }
  if Ix.Frontend.Circuit.IxonLite.verifyElabIxonLite
      (byteListOfByteArray (Ixon.ElabClaim.ser modClaim)) (byteListOfByteArray closedMod.toUTF8) != 1 then
    throw "E12-lite: verifyElabIxonLite rejected valid closed inductive module claim"

  -- 3. `Ix.Cli.ElabCmd` round-trip across all 4 `ElabOutputKind`s (full & lite),
  --    plus E-S1 (`FLAG_FULL_COMPILER` auto-dispatch & `--lite` fail-closed) and E-S2 (`--lite --out`)
  for (kind, useLite) in [
    (Ixon.ElabOutputKind.parseOnly, false),
    (Ixon.ElabOutputKind.alphaEnv, false),
    (Ixon.ElabOutputKind.ixonEnv, false),
    (Ixon.ElabOutputKind.ixonEnv, true),
    (Ixon.ElabOutputKind.singleConst, false),
    (Ixon.ElabOutputKind.singleConst, true)
  ] do
    let (cl, _, ixonEnv?, _) ← Ix.Cli.ElabCmd.buildElabArtifacts propSrc "<cli>" kind false false false useLite
    let wantFull := !useLite && (kind == .ixonEnv || kind == .singleConst)
    if cl.fullCompiler != wantFull then
      throw s!"E-S1: unexpected fullCompiler={cl.fullCompiler} for kind={repr kind} lite={useLite}"
    if (kind == .ixonEnv || kind == .singleConst) then
      let some env := ixonEnv?
        | throw s!"E-S2: buildElabArtifacts returned none Ixon.Env for kind={repr kind} lite={useLite}"
      let serBytes ← Ixon.serEnv env
      let envRt ← Ixon.deEnv serBytes
      if envRt.consts.size != env.consts.size then
        throw s!"E-S2: Ixon.Env round-trip size mismatch for kind={repr kind} lite={useLite}"
      if kind == .ixonEnv then
        let rootAddr ← hashIxonEnv envRt
        if rootAddr != cl.outputAddr then
          throw s!"E-S2: emitted .ixe root disagrees with ElabClaim.outputAddr (lite={useLite})"
    let clBytes := Ixon.ElabClaim.ser cl
    -- Auto-dispatch without passing `--lite` must accept BOTH lite and full claims.
    let okAuto ← Ix.Cli.ElabCmd.verifyElabClaimAnyKind clBytes propSrc false
    if !okAuto then
      throw s!"E-S1: auto-dispatch verifyElabClaimAnyKind rejected valid claim for kind={repr kind} lite={useLite}"
    -- Passing `--lite` (`requireLite := true`) must accept lite claims and refuse full-compiler claims.
    if wantFull then
      match Ix.Cli.ElabCmd.verifyElabClaimAnyKind clBytes propSrc true with
      | .error _ => pure ()
      | .ok _ => throw s!"E-S1: --lite failed to refuse full-compiler claim for kind={repr kind}"
    else
      let okLite ← Ix.Cli.ElabCmd.verifyElabClaimAnyKind clBytes propSrc true
      if !okLite then
        throw s!"ElabCmd: verifyElabClaimAnyKind rejected valid lite claim for kind={repr kind}"
    let badBytes := Ixon.ElabClaim.ser { cl with outputAddr := Address.blake3Pure "tampered".toUTF8 }
    let badOk ← Ix.Cli.ElabCmd.verifyElabClaimAnyKind badBytes propSrc false
    if badOk then
      throw s!"ElabCmd: verifyElabClaimAnyKind accepted tampered claim for kind={repr kind} lite={useLite}"
  -- E-S1 wire refusal: FLAG_FULL_COMPILER invalid on parseOnly/alphaEnv, reserved 0xE0 bits rejected.
  for badKind in [Ixon.ElabOutputKind.parseOnly, Ixon.ElabOutputKind.alphaEnv] do
    let badFlagClaim : Ixon.ElabClaim := {
      kind := badKind, seedPrelude := false, fullCompiler := true,
      sourceAddr := Address.blake3Pure propSrc.toUTF8,
      outputAddr := Address.blake3Pure "out".toUTF8
    }
    match Ixon.ElabClaim.de (Ixon.ElabClaim.ser badFlagClaim) with
    | .error _ => pure ()
    | .ok _ => throw s!"E-S1: ElabClaim.de accepted FLAG_FULL_COMPILER on kind={repr badKind}"

  -- 3b. ElabCmd: inductive-ending module `--kind single` round-trip (non-lite & lite),
  --     empty-module `--kind single` rejection, and non-lite `--kind ixon --with-exports` refusal
  let indEndSrc := "inductive SoloCli : Type\n  | x : SoloCli\n  | y : SoloCli"
  for useLite in [false, true] do
    let (cl, _, _, _) ← Ix.Cli.ElabCmd.buildElabArtifacts indEndSrc "<cli-ind>" .singleConst false false false useLite
    let ok ← Ix.Cli.ElabCmd.verifyElabClaimAnyKind (Ixon.ElabClaim.ser cl) indEndSrc useLite
    if !ok then
      throw s!"ElabCmd: singleConst round-trip failed on inductive-ending module (lite={useLite})"
    match Ix.Cli.ElabCmd.buildElabArtifacts "" "<empty>" .singleConst true false false useLite with
    | .ok _ => throw s!"ElabCmd: accepted empty module for --kind single (lite={useLite})"
    | .error _ => pure ()
    let fakeEmpty : Ixon.ElabClaim := {
      kind := .singleConst, seedPrelude := true,
      sourceAddr := Address.blake3Pure "".toUTF8,
      outputAddr := Address.blake3Pure "zero".toUTF8
    }
    let emptyOk ← Ix.Cli.ElabCmd.verifyElabClaimAnyKind (Ixon.ElabClaim.ser fakeEmpty) "" useLite
    if emptyOk then
      throw s!"ElabCmd: verifyElabClaimAnyKind accepted empty module for --kind single (lite={useLite})"
  match Ix.Cli.ElabCmd.buildElabArtifacts propSrc "<cli-ixon-exp>" .ixonEnv false false true false with
  | .ok _ => throw "ElabCmd: accepted unsupported non-lite --kind ixon --with-exports"
  | .error _ => pure ()
  return true

def testE12LiteAndElabCmd : Bool :=
  match testE12LiteAndElabCmdResult with
  | .ok b => b
  | .error _ => false

/-! ## 23b. `ix elab` Kernel Notes (the axioms of the emitted environment, no role binding) -/

def testElabKernelNotesResult : Except String Bool := do
  let mentions (lines : List String) (part : String) : Bool :=
    lines.any fun l => (l.splitOn part).length > 1
  let envOf (src : String) (seedPrelude : Bool) : Except String Ixon.Env := do
    let (_, _, env?, _) ← Ix.Cli.ElabCmd.buildElabArtifacts src "<notes>" .ixonEnv seedPrelude false false false
    match env? with
    | some env => pure env
    | none     => throw "ElabCmd: no Ixon environment for --kind ixon"
  -- The quickstart source over the default prelude: the prelude's 19 primitive axioms and `Char`.
  let quick ← envOf "def idNat (n : Nat) : Nat := n\n" true
  let preludeAxioms := #["Char", "Char.ofNat", "Char.toNat", "Char.utf8Size",
    "Nat.add", "Nat.beq", "Nat.ble", "Nat.div", "Nat.mod", "Nat.mul", "Nat.pow", "Nat.pred", "Nat.sub",
    "String.append", "String.back", "String.isEmpty", "String.length", "String.push",
    "String.singleton", "String.utf8ByteSize"]
  let quickAxioms := Ix.Cli.ElabCmd.envAxiomNames quick
  if quickAxioms != preludeAxioms then
    throw s!"the quickstart environment's axioms are not the 20 the notes and docs name: {quickAxioms}"
  let quickNotes := Ix.Cli.ElabCmd.kernelNotes quick true
  unless mentions quickNotes "20 axiom(s)" && mentions quickNotes "Nat.add" &&
      mentions quickNotes "not Lean's Init" && mentions quickNotes "no role binding" do
    throw s!"ix elab notes for the quickstart environment do not name its axioms, the prelude and the missing role binding: {quickNotes}"
  -- A module that declares what it uses, without the prelude: no axiom, one note.
  let clean ← envOf "inductive U : Type\n  | mk : U\n\ndef idU (u : U) : U := u\n" false
  unless (Ix.Cli.ElabCmd.envAxiomNames clean).isEmpty do
    throw s!"a prelude-free module without axioms lists axioms: {Ix.Cli.ElabCmd.envAxiomNames clean}"
  let cleanNotes := Ix.Cli.ElabCmd.kernelNotes clean false
  unless cleanNotes.length == 1 && mentions cleanNotes "no role binding" do
    throw s!"ix elab notes for a clean prelude-free module should be the role-binding note alone: {cleanNotes}"
  -- A user axiom is listed.
  let withAxiom ← envOf "inductive U : Type\n  | mk : U\n\naxiom extra : U\n" false
  unless Ix.Cli.ElabCmd.envAxiomNames withAxiom == #["extra"] do
    throw s!"a user axiom is not listed: {Ix.Cli.ElabCmd.envAxiomNames withAxiom}"
  return true

def testElabKernelNotes : Bool :=
  match testElabKernelNotesResult with
  | .ok b => b
  | .error _ => false

/-! ## 24. Red-Team Soundness, >64-Command Fuel, and E12-Lite Fail-Closed Hardening -/

def testRedTeamHardeningResult : Except String Bool := do
  -- 1. > 64 commands (80 defs) must ALL elaborate with zero silent tail truncation
  let defs80 := String.intercalate "\n" ((List.range 80).map fun i => s!"def d{i} : Nat := {i}")
  let (stx80, _) ← parseModuleWithEnv defs80 "<80cmds>"
  let env80M ← elabModuleSyntax stx80 IxElabEnv.empty true
  let env80P ← elabModuleSyntaxCorePure stx80 IxElabEnv.empty true
  for i in [0, 63, 64, 79] do
    let nm := Name.simple s!"d{i}"
    if !env80M.contains nm then
      throw s!"80-cmd monadic elab silently dropped {nm}"
    if !env80P.contains nm then
      throw s!"80-cmd CorePure elab silently dropped {nm}"
  -- Verify Pass 1 fuel exhaustion fails closed (returns `.error`, never `.ok`)
  let oneStx := Syntax.mkNode SyntaxKind.defDecl #[]
  match Ix.Frontend.processCommandListPass1 0 [oneStx] {} with
  | .ok _ => throw "processCommandListPass1 returned .ok on fuel = 0!"
  | .error _ => pure ()

  -- 2. Concrete soundness escapes must be refused by BOTH monadic & CorePure elaborators
  let badProgs : List (String × String) := [
    ("non-function app (0 : Nat) 0",
      "theorem bogus : False := (0 : Nat) 0"),
    ("proj head args ignored in isDefEq",
      "structure Box : Type where\n  f : Nat → Nat\ntheorem bogus (b : Box) : Eq (b.f 0) (b.f 1) := by rfl"),
    ("unresolved self recursion theorem",
      "theorem bogus : False := bogus"),
    ("unresolved self recursion def",
      "def loop (n : Nat) : Nat := loop n"),
    ("unresolved mutual recursion",
      "def mutA : False := mutB\ndef mutB : False := mutA"),
    ("unresolved let rec recursion",
      "theorem bogus : False := let rec loop : False := loop; loop"),
    ("bogus constructor return type (False)",
      "inductive Fake : Prop\n  | proof : False"),
    ("bogus constructor parameter argument",
      "inductive FakeP (α : Type) : Prop\n  | proof : FakeP Nat"),
    ("safe def referencing unsafe def",
      "unsafe def uVal : Nat := 1\ndef sVal : Nat := uVal"),
    ("safe theorem referencing partial def",
      "partial def pFalse : False := pFalse\ntheorem bogus : False := pFalse"),
    ("partial def referencing unsafe def",
      "unsafe def uVal : Nat := 1\npartial def pVal : Nat := uVal"),
    ("safe inductive referencing unsafe def",
      "unsafe axiom UType : Type\ninductive BadInd : Type\n  | mk (x : UType) : BadInd")
  ]
  for (label, src) in badProgs do
    let (stx, _) ← parseModuleWithEnv src s!"<{label}>"
    match elabModuleSyntax stx IxElabEnv.empty true with
    | .ok _ => throw s!"monadic elab ACCEPTED soundness escape: {label}"
    | .error _ => pure ()
    match elabModuleSyntaxCorePure stx IxElabEnv.empty true with
    | .ok _ => throw s!"CorePure elab ACCEPTED soundness escape: {label}"
    | .error _ => pure ()

  -- Positive control: partial def referencing partial def IS allowed
  let partialChainSrc := "partial def p1 : Nat := 1\npartial def p2 : Nat := p1"
  let (stxPC, _) ← parseModuleWithEnv partialChainSrc "<partial-chain>"
  let _ ← elabModuleSyntax stxPC IxElabEnv.empty true
  let _ ← elabModuleSyntaxCorePure stxPC IxElabEnv.empty true

  -- 3. Large elimination check: 1-ctor Prop inductive with non-Prop field MUST NOT get motive universe
  let propIndSrc := "
    inductive WrapNat : Prop
      | mk (n : Nat) : WrapNat

    inductive PropUnit : Prop
      | unit : PropUnit
  "
  let (stxPI, _) ← parseModuleWithEnv propIndSrc "<prop-elim>"
  let envPI ← elabModuleSyntaxCorePure stxPI IxElabEnv.empty true
  match envPI.find? (Name.mkStr2 "WrapNat" "rec") with
  | some (.recInfo rval) =>
    if rval.cnst.levelParams.size != 0 then
      throw s!"WrapNat.rec illegally allowed large elimination (levelParams = {rval.cnst.levelParams.size})"
  | _ => throw "WrapNat.rec missing"
  match envPI.find? (Name.mkStr2 "PropUnit" "rec") with
  | some (.recInfo rval) =>
    if rval.cnst.levelParams.size != 1 then
      throw s!"PropUnit.rec should allow large elimination (levelParams = {rval.cnst.levelParams.size})"
  | _ => throw "PropUnit.rec missing"

  -- 4. IxonLite hardening: TagN >= 2^64 overflow refusal, unsupported construct refusal,
  --    and explicit singleConst target resolution (never prelude or auxiliary .casesOn!)
  if (Ix.Frontend.Circuit.IxonLite.encodeTagNAcc? 0 0 (2 ^ 64) .nil).isSome then
    throw "IxonLite: encodeTagNAcc? accepted 2^64 overflow!"
  if (Ix.Frontend.Circuit.IxonLite.encodeTagNAcc? 0 0 (2 ^ 64 - 1) .nil).isNone then
    throw "IxonLite: encodeTagNAcc? rejected valid 2^64 - 1!"

  -- Reject non-contract .mdata in IxonLite
  let propSort := Ix.Frontend.Expr.mkSort Ix.Frontend.Level.mkZero
  let badMDataExpr := Ix.Expr.mdata #[(Name.simple "unknown.tag", .ofNat 1)] propSort ⟨ByteArray.empty⟩
  let badMDataEnv := IxElabEnv.empty.addConst (.axiomInfo {
    cnst := { name := Name.simple "badM", levelParams := #[], type := badMDataExpr }
    isUnsafe := false
  })
  match Ix.Frontend.Circuit.IxonLite.compileClosedEnvLite badMDataEnv with
  | .ok _ => throw "IxonLite: accepted non-contract .mdata!"
  | .error _ => pure ()

  -- Reject non-ordinary lam semantic contract in IxonLite
  let badContractEnv := IxElabEnv.empty.addConst (.defnInfo {
    cnst := {
      name := Name.simple "badC", levelParams := #[]
      type := Ix.Frontend.Expr.mkForallE (Name.simple "x") propSort propSort .default
    }
    value := Ix.Frontend.Expr.mkLamContract (Name.simple "x") propSort (Ix.Frontend.Expr.mkBVar 0) .default { uses := .linear }
    hints := .abbrev, safety := .safe, all := #[Name.simple "badC"]
  })
  match Ix.Frontend.Circuit.IxonLite.compileClosedEnvLite badContractEnv with
  | .ok _ => throw "IxonLite: accepted non-ordinary lam contract!"
  | .error _ => pure ()

  -- Reject mutual inductive in IxonLite
  let mutSrc := "inductive EvenM : Type\n  | zero : EvenM\n  | s : OddM → EvenM\ninductive OddM : Type\n  | s : EvenM → OddM"
  let (mutStx, _) ← parseModuleWithEnv mutSrc "<mut>"
  let mutEnv ← elabModuleSyntaxCorePure mutStx IxElabEnv.empty false
  match Ix.Frontend.Circuit.IxonLite.compileClosedEnvLite mutEnv with
  | .ok _ => throw "IxonLite: accepted mutual inductive!"
  | .error _ => pure ()

  -- Explicit singleConst resolution: empty module rejected; inductive-ending module selects `MyInd` (not `MyInd.casesOn`)
  let emptySrc := ""
  let emptyClaim : Ixon.ElabClaim := {
    kind := .singleConst, seedPrelude := true,
    sourceAddr := Address.blake3Pure emptySrc.toUTF8,
    outputAddr := Address.blake3Pure "zero".toUTF8
  }
  if Ix.Frontend.Circuit.IxonLite.verifyElabSingleConstLite
      (byteListOfByteArray (Ixon.ElabClaim.ser emptyClaim)) (byteListOfByteArray emptySrc.toUTF8) != 0 then
    throw "IxonLite: verifyElabSingleConstLite accepted empty module with seedPrelude=true!"

  let indOnlySrc := "inductive SoloInd : Type\n  | a : SoloInd\n  | b : SoloInd"
  let (indOnlyStx, _) ← parseModuleWithEnv indOnlySrc "<solo>"
  let indOnlyEnv ← elabModuleSyntaxCorePure indOnlyStx IxElabEnv.empty false
  let indOnlyLite ← Ix.Frontend.Circuit.IxonLite.compileClosedEnvLite indOnlyEnv
  match Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget indOnlyStx indOnlyLite with
  | none => throw "IxonLite: resolveSingleConstTarget failed on SoloInd"
  | some (nm, dig) =>
    if nm != Name.simple "SoloInd" then
      throw s!"IxonLite: resolveSingleConstTarget picked {nm} instead of SoloInd"
    let soloClaim : Ixon.ElabClaim := {
      kind := .singleConst, seedPrelude := false,
      sourceAddr := Address.blake3Pure indOnlySrc.toUTF8,
      outputAddr := Ix.Frontend.Circuit.IxonLite.addressOfDigestWords dig
    }
    let soloClaimW := byteListOfByteArray (Ixon.ElabClaim.ser soloClaim)
    let soloSrcW := byteListOfByteArray indOnlySrc.toUTF8
    if Ix.Frontend.Circuit.IxonLite.verifyElabSingleConstLite soloClaimW soloSrcW != 1 then
      throw "IxonLite: verifyElabSingleConstLite rejected valid SoloInd claim"
    if Ix.Frontend.Circuit.IxonLite.verifyElabNamedConstLite (Name.simple "SoloInd") soloClaimW soloSrcW != 1 then
      throw "IxonLite: verifyElabNamedConstLite rejected valid SoloInd claim"
    if Ix.Frontend.Circuit.IxonLite.verifyElabNamedConstLite (Name.mkStr2 "SoloInd" "a") soloClaimW soloSrcW != 0 then
      throw "IxonLite: verifyElabNamedConstLite accepted wrong target name"

  -- 5. AuxDecls large-elimination hardening (#121 P2 #1):
  --    (a) 1-ctor Prop inductive whose non-Prop field appears only inside a compound index expr
  --    (b) Universe-polymorphic multi-ctor inductive (`Sort u`, mayBeZero=true)
  let polyElimSrc := "
    inductive BoxedIdx : Nat → Prop
      | mk (n : Nat) : BoxedIdx (Nat.succ n)

    inductive PolyTwo.{u} : Sort u
      | a : PolyTwo.{u}
      | b : PolyTwo.{u}
  "
  let (stxPE, _) ← parseModuleWithEnv polyElimSrc "<poly-elim>"
  let envPE ← elabModuleSyntaxCorePure stxPE IxElabEnv.empty true
  match envPE.find? (Name.mkStr2 "BoxedIdx" "rec") with
  | some (.recInfo rval) =>
    if rval.cnst.levelParams.size != 0 then
      throw s!"BoxedIdx.rec illegally allowed large elimination on non-bare index arg (levelParams = {rval.cnst.levelParams.size})"
  | _ => throw "BoxedIdx.rec missing"
  match envPE.find? (Name.mkStr2 "PolyTwo" "rec") with
  | some (.recInfo rval) =>
    if rval.cnst.levelParams.size != 1 then
      throw s!"PolyTwo.rec illegally allowed large elimination on Sort u (levelParams = {rval.cnst.levelParams.size})"
  | _ => throw "PolyTwo.rec missing"

  -- 6. IxonLite inertUsers exclusion (#122 P1 #2):
  --    `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, and transitive users excluded from `claimable`
  let propType := Ix.Frontend.Expr.mkSort Ix.Frontend.Level.mkZero
  let u0 := Ix.Frontend.Level.mkParam (Name.simple "u")
  let sorryTy := Ix.Frontend.Expr.mkForallE (Name.simple "α") (Ix.Frontend.Expr.mkSort u0)
    (Ix.Frontend.Expr.mkForallE (Name.simple "synthetic") propType (Ix.Frontend.Expr.mkBVar 1) .default) .default
  let trustTy := Ix.Frontend.Expr.mkForallE (Name.simple "a") propType propType .default
  let reduceTy := Ix.Frontend.Expr.mkForallE (Name.simple "a") propType trustTy .default
  let inertEnv := IxElabEnv.empty
    |>.addConst (.axiomInfo {
      cnst := { name := Name.simple "sorryAx", levelParams := #[Name.simple "u"], type := sorryTy }
      isUnsafe := false
    })
    |>.addConst (.axiomInfo {
      cnst := { name := Name.mkStr2 "Lean" "trustCompiler", levelParams := #[], type := trustTy }
      isUnsafe := false
    })
    |>.addConst (.axiomInfo {
      cnst := { name := Name.mkStr2 "Lean" "ofReduceBool", levelParams := #[], type := reduceTy }
      isUnsafe := false
    })
    |>.addConst (.axiomInfo {
      cnst := { name := Name.simple "GoodProp", levelParams := #[], type := propType }
      isUnsafe := false
    })
    |>.addConst (.thmInfo {
      cnst := { name := Name.simple "badSorryUser", levelParams := #[], type := Ix.Frontend.Expr.mkConst (Name.simple "GoodProp") #[] }
      value := Ix.Frontend.Expr.mkApp
        (Ix.Frontend.Expr.mkApp (Ix.Frontend.Expr.mkConst (Name.simple "sorryAx") #[Ix.Frontend.Level.mkZero])
          (Ix.Frontend.Expr.mkConst (Name.simple "GoodProp") #[]))
        (Ix.Frontend.Expr.mkConst (Name.simple "GoodProp") #[])
      all := #[Name.simple "badSorryUser"]
    })
    |>.addConst (.thmInfo {
      cnst := { name := Name.simple "badTransitiveUser", levelParams := #[], type := Ix.Frontend.Expr.mkConst (Name.simple "GoodProp") #[] }
      value := Ix.Frontend.Expr.mkConst (Name.simple "badSorryUser") #[]
      all := #[Name.simple "badTransitiveUser"]
    })
    |>.addConst (.defnInfo {
      cnst := {
        name := Name.simple "cleanId", levelParams := #[],
        type := Ix.Frontend.Expr.mkForallE (Name.simple "p") propType propType .default
      }
      value := Ix.Frontend.Expr.mkLam (Name.simple "p") propType (Ix.Frontend.Expr.mkBVar 0) .default
      hints := .abbrev, safety := .safe, all := #[Name.simple "cleanId"]
    })
  let inertLite ← Ix.Frontend.Circuit.IxonLite.compileClosedEnvLite inertEnv
  let isClaimable (nm : Ix.Name) : Bool :=
    match Ix.Frontend.Circuit.IxonLite.lookupNameAddr nm inertLite.named with
    | none => false
    | some a => Ix.Frontend.Circuit.IxonLite.digestInList a inertLite.claimable
  for badNm in [Name.simple "sorryAx", Name.mkStr2 "Lean" "trustCompiler",
                Name.mkStr2 "Lean" "ofReduceBool", Name.simple "badSorryUser",
                Name.simple "badTransitiveUser"] do
    if isClaimable badNm then
      throw s!"IxonLite: inert axiom or transitive user '{badNm}' leaked into claimable!"
  for goodNm in [Name.simple "GoodProp", Name.simple "cleanId"] do
    if !isClaimable goodNm then
      throw s!"IxonLite: clean constant '{goodNm}' missing from claimable!"

  -- 7. IxonLite `canonLiteUniv?` parity against `Ixon.canonUniv` (#122 P1 #2)
  let rec liteToIxonUniv : Ix.Frontend.Circuit.IxonLite.LiteUniv → Ixon.Univ
    | .zero => .zero
    | .succ u => .succ (liteToIxonUniv u)
    | .max a b => .max (liteToIxonUniv a) (liteToIxonUniv b)
    | .imax a b => .imax (liteToIxonUniv a) (liteToIxonUniv b)
    | .var i => .var i.toUInt64
  let univVectors : List Ix.Frontend.Circuit.IxonLite.LiteUniv := [
    .max (.succ .zero) (.var 0),
    .max (.var 0) (.succ .zero),
    .max (.succ .zero) (.succ (.var 0)),
    .max (.succ (.succ .zero)) (.succ (.var 0)),
    .max (.succ (.var 0)) (.succ (.var 1)),
    .max (.var 1) (.var 0),
    .max (.var 2) (.max (.var 0) (.var 1)),
    .succ (.max (.var 0) (.var 1)),
    .imax (.succ .zero) (.var 0),
    .imax (.succ (.succ .zero)) (.var 0),
    .imax (.var 0) (.var 0),
    .imax (.succ (.var 0)) (.var 0),
    .imax (.succ (.var 0)) (.var 1),
    .imax (.succ (.succ (.var 0))) (.var 0),
    .imax (.var 0) (.var 1),
    .imax (.var 0) (.succ (.var 1))
  ]
  for u in univVectors do
    match Ix.Frontend.Circuit.IxonLite.canonLiteUniv? u with
    | none => throw s!"IxonLite: canonLiteUniv? unexpectedly rejected standard univ {repr u}"
    | some cu =>
      let got := liteToIxonUniv cu
      let expected := Ixon.canonUniv (liteToIxonUniv u)
      if got != expected then
        throw s!"IxonLite: canonLiteUniv? mismatch on {repr u}: got {repr got}, expected {repr expected}"
  -- Unsupported nested polymorphic patterns (and `imax (succ^k (var i)) (var j)` for `k ≥ 2, i ≠ j`)
  -- must fail closed (`none`)
  for badU in [
    Ix.Frontend.Circuit.IxonLite.LiteUniv.imax (.max (.var 0) (.var 1)) (.var 2),
    Ix.Frontend.Circuit.IxonLite.LiteUniv.succ (.imax (.var 0) (.var 1)),
    Ix.Frontend.Circuit.IxonLite.LiteUniv.imax (.succ (.succ (.var 0))) (.var 1)
  ] do
    if (Ix.Frontend.Circuit.IxonLite.canonLiteUniv? badU).isSome then
      throw s!"IxonLite: canonLiteUniv? failed to reject unsupported nested univ {repr badU}"
  return true

def testRedTeamHardening : Bool :=
  match testRedTeamHardeningResult with
  | .ok b => b
  | .error _ => false

/-! ## 24b. Leftover Universe Level Metavariables Are Refused (never defaulted to 0) -/

/-- Both elaborators on `src` with the prelude: `(monadic, in-circuit)`. -/
def elabBothForLevels (src : String) : Except String IxElabEnv × Except String IxElabEnv :=
  let run (core : Bool) : Except String IxElabEnv := do
    let (stx, _) ← parseModuleWithEnv src "<levels>"
    if core then elabModuleSyntaxCorePure stx IxElabEnv.empty true
    else elabModuleSyntax stx IxElabEnv.empty true
  (run false, run true)

/-- Sources in which a universe level is fixed by nothing. Each was accepted before with the level
    set to `0` (`pu : PUnit.{0}`, `pe : ∀ (a : PUnit.{0}), a = a`, a constructor `Q.a : Q.{0}` of
    `Q.{u}`); the first five are well typed at `0`, so the kernel accepted them too. With the
    place the error must name. -/
def leftoverLevelCases : List (String × String × String) := [
  ("def without a type", "def pu := PUnit.unit", "type of the declaration"),
  ("theorem binder", "theorem pe (a : PUnit) : a = a := Eq.refl a", "type of the declaration"),
  ("axiom", "axiom pa : PUnit → PUnit", "type of the axiom"),
  ("value only", "def k : Nat := (fun (_ : PUnit) => 0) PUnit.unit", "value of the declaration"),
  ("structure field", "structure SP where\n  x : PUnit", "structure constructor type"),
  ("constructor field", "inductive W : Type\n  | mk : PUnit → W", "constructor type"),
  ("inductive index", "inductive V : PUnit → Type\n  | mk : V PUnit.unit", "type of the inductive declaration"),
  ("constructor result of a universe-polymorphic inductive",
    "inductive Q.{u} : Type u\n  | a : Q", "constructor type")
]

/-- Sources whose universe levels are all fixed (by a declared universe, by the expected type, or
    by unification), with a declaration to look at and the levels its type must carry. -/
def determinedLevelCases : List (String × String × Ix.Name × List Ix.Level) := [
  ("expected type fixes the level", "universe v\ndef pv : PUnit.{v} := PUnit.unit", Name.simple "pv",
    [Ix.Frontend.Level.mkParam (Name.simple "v")]),
  ("explicit constructor result", "inductive Q.{u} : Type u\n  | a : Q.{u}", Name.mkStr2 "Q" "a",
    [Ix.Frontend.Level.mkParam (Name.simple "u")]),
  ("the body fixes a level of the header", "universe v\ndef hb (x : PUnit) : PUnit.{v} := x", Name.simple "hb",
    [Ix.Frontend.Level.mkParam (Name.simple "v"), Ix.Frontend.Level.mkParam (Name.simple "v")]),
  ("Unit", "def un : Unit := ()", Name.simple "un", [])
]

/-- The level arguments of the constants in `e`, in order. -/
partial def constLevelArgs : Ix.Expr → List Ix.Level
  | .const _ us _ => us.toList
  | .app f a _ => constLevelArgs f ++ constLevelArgs a
  | .lam _ t b _ _ => constLevelArgs t ++ constLevelArgs b
  | .forallE _ t b _ _ => constLevelArgs t ++ constLevelArgs b
  | .letE _ t v b _ _ => constLevelArgs t ++ constLevelArgs v ++ constLevelArgs b
  | .proj _ _ s _ => constLevelArgs s
  | .mdata _ x _ => constLevelArgs x
  | _ => []

def testLeftoverLevelMVarsResult : Except String Bool := do
  for (label, src, place) in leftoverLevelCases do
    let (m, c) := elabBothForLevels src
    unless isErrorMentioning m ["could not determine a universe level", place] do
      throw s!"monadic elaborator did not refuse '{label}' at the {place}: {match m with | .ok _ => "accepted" | .error e => e}"
    unless isErrorMentioning c ["could not determine a universe level"] do
      throw s!"in-circuit elaborator did not refuse '{label}': {match c with | .ok _ => "accepted" | .error e => e}"
  for (label, src, nm, expected) in determinedLevelCases do
    let (m, c) := elabBothForLevels src
    for (who, r) in [("monadic", m), ("in-circuit", c)] do
      match r with
      | .error e => throw s!"{who} elaborator refused '{label}': {e}"
      | .ok env =>
        match env.find? nm with
        | none => throw s!"{who} elaborator: the declaration is missing for {label}"
        | some ci =>
          unless constLevelArgs ci.getCnst.type == expected do
            throw s!"{who} elaborator: the declaration of {label} carries other levels than expected"
  return true

def testLeftoverLevelMVars : Bool :=
  match testLeftoverLevelMVarsResult with
  | .ok b => b
  | .error _ => false

/-! ## 24c. K Target and Elimination Level Agree With Lean's Kernel

Each inductive below is declared twice: to Lean, here, and to the frontend, in `kTargetSrc`.
The frontend's recursor must carry Lean's `k` flag (`init_K_target`, `inductive.cpp`) and
Lean's level-parameter count, which is one more than the inductive's when the recursor
eliminates into any sort (`elim_only_at_universe_zero`). The conditions of the K rule, each
with a case on each side: result level zero (`KIdx` against `KType`), one constructor
(`KParam` against `KTwo` and `KFalse`), zero fields (`KTrue` against `KField`); an index does
not block K (`KIdx`). The one-type condition is shown on its positive side only (`KTrue`):
the frontend groups a block by mutual reference, so in a block of two or more types every
member has a constructor with a field, and no such block reaches the condition (`KMA`/`KMB`
is one).

Elimination level: a block of two or more types eliminates only into `Prop` (`KEA`/`KEB`,
`KOA`/`KOB`, each type with at most one constructor), an empty one into any sort (`KFalse`).
With one constructor, every field must live in `Prop`, as its inferred sort decides, or occur
as an argument of the result type. Fields in `Prop`: a `∀` over `Prop` (`EPiProp`), a
`β`-redex (`EBeta`), a parameter in `Prop` (`EParamProp`), a function type into `Prop`
(`EForallTrue`); not in `Prop`: `Nat` (`ENat`), `α : Sort u` (`ESort`). A field that is an
index argument (`EBare`) allows it; one buried in an index argument (`EBoxed`) does not. -/

namespace Tests.Ix.Frontend.KRef

inductive KTrue : Prop
  | intro : KTrue

inductive KParam (n : Nat) : Prop
  | mk : KParam n

inductive KIdx : Nat → Prop
  | mk : KIdx 0

inductive KField : Prop
  | mk : True → KField

inductive KTwo : Prop
  | a : KTwo
  | b : KTwo

inductive KType : Nat → Type
  | mk : KType 0

inductive KFalse : Prop

mutual
inductive KMA : Nat → Prop
  | ma : KMB 0 → KMA 0
inductive KMB : Nat → Prop
  | mb : KMA 0 → KMB 0
  | mb0 : KMB 0
end

mutual
inductive KEA : Prop
  | ea : KEB → KEA
inductive KEB : Prop
  | eb : KEA → KEB
end

mutual
inductive KOA : Prop
  | oa : KOB → KOA
inductive KOB : Prop
  | ob : KOA → KOB → KOB
end

inductive EPiProp : Prop
  | mk : (∀ (Q : Prop), Q) → EPiProp

inductive EBeta : Prop
  | mk : ((fun (x : Prop) => x) True) → EBeta

inductive EParamProp (p : Prop) : Prop
  | mk : p → EParamProp p

inductive ESort.{u} (α : Sort u) : Prop
  | mk : α → ESort α

inductive EBare : Nat → Nat → Prop
  | mk (n : Nat) : EBare 0 n

inductive EBoxed : Nat → Prop
  | mk (n : Nat) : EBoxed (Nat.succ n)

inductive EForallTrue : Prop
  | mk : (Nat → True) → EForallTrue

inductive ENat : Prop
  | mk : Nat → ENat

end Tests.Ix.Frontend.KRef

/-- The declarations of `Tests.Ix.Frontend.KRef`, for the frontend. -/
def kTargetSrc : String := "
inductive KTrue : Prop
  | intro : KTrue

inductive KParam (n : Nat) : Prop
  | mk : KParam n

inductive KIdx : Nat → Prop
  | mk : KIdx 0

inductive KField : Prop
  | mk : True → KField

inductive KTwo : Prop
  | a : KTwo
  | b : KTwo

inductive KType : Nat → Type
  | mk : KType 0

inductive KFalse : Prop

inductive KMA : Nat → Prop
  | ma : KMB 0 → KMA 0

inductive KMB : Nat → Prop
  | mb : KMA 0 → KMB 0
  | mb0 : KMB 0

inductive KEA : Prop
  | ea : KEB → KEA

inductive KEB : Prop
  | eb : KEA → KEB

inductive KOA : Prop
  | oa : KOB → KOA

inductive KOB : Prop
  | ob : KOA → KOB → KOB

inductive EPiProp : Prop
  | mk : (∀ (Q : Prop), Q) → EPiProp

inductive EBeta : Prop
  | mk : ((fun (x : Prop) => x) True) → EBeta

inductive EParamProp (p : Prop) : Prop
  | mk : p → EParamProp p

inductive ESort.{u} (α : Sort u) : Prop
  | mk : α → ESort α

inductive EBare : Nat → Nat → Prop
  | mk (n : Nat) : EBare 0 n

inductive EBoxed : Nat → Prop
  | mk (n : Nat) : EBoxed (Nat.succ n)

inductive EForallTrue : Prop
  | mk : (Nat → True) → EForallTrue

inductive ENat : Prop
  | mk : Nat → ENat
"

/-- The frontend's recursor for each `KRef` inductive and for the seeded `True`, `Eq` and `And`:
    its name, `k` flag and level-parameter count. -/
def kTargetFrontendRecs : Except String (List (String × Bool × Nat)) := do
  let (stx, _) ← parseModuleWithEnv kTargetSrc "<k-target>"
  let env ← elabModuleSyntaxCorePure stx IxElabEnv.empty true
  ["True", "Eq", "And", "KTrue", "KParam", "KIdx", "KField", "KTwo", "KType", "KFalse",
   "KMA", "KMB", "KEA", "KEB", "KOA", "KOB", "EPiProp", "EBeta", "EParamProp", "ESort", "EBare",
   "EBoxed", "EForallTrue", "ENat"].mapM fun n =>
    match env.find? (Name.mkStr2 n "rec") with
    | some (.recInfo r) => pure (n, r.k, r.cnst.levelParams.size)
    | _ => throw s!"{n}.rec missing"

run_meta do
  let rows ← match kTargetFrontendRecs with
    | .ok rows => pure rows
    | .error e => throwError s!"K-target: {e}"
  let env ← Lean.getEnv
  let mut mismatches : Array String := #[]
  for (n, k, lps) in rows do
    let base := if ["True", "Eq", "And"].contains n then Lean.Name.anonymous
      else `Tests.Ix.Frontend.KRef
    let leanRec := base ++ (Lean.Name.mkSimple n) ++ `rec
    let some (Lean.ConstantInfo.recInfo r) := Lean.Environment.find? env leanRec
      | throwError s!"{leanRec} missing"
    unless r.k == k do
      mismatches := mismatches.push s!"{n}.rec: the frontend's k is {k}, Lean's {r.k}"
    unless r.levelParams.length == lps do
      mismatches := mismatches.push s!"{n}.rec: the frontend's recursor has {lps} level \
        parameters, Lean's {r.levelParams.length} (elimination level)"
  unless mismatches.isEmpty do
    throwError s!"frontend recursors disagree with Lean's kernel:\n{"\n".intercalate mismatches.toList}"

/-! Lean's kernel reaches an inductive type's indices and result sort by whnf, so it accepts a
type written through a definition: with `def MyProp : Type := Prop`, `inductive WT : MyProp`
gets `k = true`; with `def Pred : Type := Nat → Prop`, `inductive WP : Pred` has one index. The
frontend counts indices and reads the result level syntactically, so it refuses such a type
rather than misjudge it; the same declarations with the type written out are accepted and agree
with Lean (`KTrue`, `KIdx` above). -/
def kHiddenSortSrcs : List (String × String) := [
  ("sort behind a definition", "
def MyProp : Type := Prop
inductive WT : MyProp
  | mk : WT
"),
  ("index behind a definition", "
def Pred : Type := Nat → Prop
inductive WP : Pred
  | mk : WP 0
"),
  ("sort behind a definition after an index", "
def MyProp : Type := Prop
inductive WI : Nat → MyProp
  | mk : WI 0
")]

run_meta do
  for (label, src) in kHiddenSortSrcs do
    let res : Except String IxElabEnv := do
      let (stx, _) ← parseModuleWithEnv src "<hidden-sort>"
      elabModuleSyntaxCorePure stx IxElabEnv.empty true
    match res with
    | .ok _ => throwError s!"inductive type with a hidden sort or index ({label}): the frontend accepted it"
    | .error e =>
      unless (e.splitOn "must end in a sort written out").length > 1 do
        throwError s!"inductive type with a hidden sort or index ({label}): refused for another reason: {e}"

/-! ## 25. Frontend Output Checked by IxCK (strict record check, with must-reject cases)

These cases need the compiled kernel, so they run in `IxTests` (`frontend-ixck`) and not in the
`run_meta` block below. Each one takes the environment bytes exactly as `ix elab --out` writes
them (`Ix.Cli.ElabCmd.buildElabArtifacts` / `buildOracleEnv`, then `Ixon.serEnv`) and runs
`ixck check` in its default, strict configuration: named mode, no `--allow-user-axioms`, no
`--allow-declined`.

A prelude-free environment is checked whole (every declaration a subject). An environment over
the seeded prelude is checked with an explicit selection (`ixck check --consts`): a whole run of
any prelude-seeded environment is refused at the run level before it yields per-subject
verdicts. The prelude's `Bool.rec` and `PUnit.rec`, as the frontend generates them, are not
among the keys IxCK's reading of their inductives emits, and the driver refuses a run in which a
selected key was not emitted (`CheckLeanTargets.results`, fail closed, exit 3); `ixck check`
does the same. In a selected run they are at most support records, so the subjects' own
verdicts are what the cases assert. -/

namespace Tests.Ix.Frontend.Ixck

open _root_.Ix.Cli.CheckLeanCmd

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- A module that needs nothing from the seeded prelude. -/
def cleanSrc : String :=
  "inductive U : Type\n  | mk : U\n\ndef idU (u : U) : U := u\n"

/-- `cleanSrc` with one change: an axiom, and a definition that uses it. -/
def userAxiomSrc : String :=
  cleanSrc ++ "\naxiom extra : U\n\ndef useExtra : U := idU extra\n"

/-- A definition over the seeded prelude that calls `Nat.add`, which the prelude seeds as an axiom. -/
def preludeAxiomSrc : String :=
  "def addOne (n : Nat) : Nat := Nat.add n 1\n"

/-- A true statement that `norm_num` accepts and has no proof term for. -/
def oracleSrc : String :=
  "theorem two_pow_lt : 2 ^ 5 + 3 < 40 := by\n  norm_num\n"

/-- `cleanSrc` plus a true theorem closed with the oracle axiom directly. Its statement names no
    constant, so the oracle axiom is its only dependency that IxCK can fail. -/
def oracleTermSrc : String :=
  cleanSrc ++ "\ntheorem byOracle : ∀ (p : Prop), p → p := _Ix.decideCert (∀ (p : Prop), p → p)\n"

/-- The subjects of `cleanSrc`, every one accepted. -/
def cleanLabels : List String := ["U", "U.mk", "U.rec", "U.casesOn", "U.recOn", "idU"]

/-- The `.ixe` bytes `ix elab <src> --out` writes: `--no-prelude` when `!seedPrelude`,
    `--decide-oracle` when `oracle`. -/
def elabOutBytes (src : String) (seedPrelude : Bool) (oracle : Bool := false) : IO ByteArray := do
  let ixonEnv ←
    if oracle then do
      let (_, env) ← IO.ofExcept (Ix.Cli.ElabCmd.buildOracleEnv src "<frontend-ixck>" seedPrelude)
      pure env
    else do
      let (_, _, env?, _) ← IO.ofExcept
        (Ix.Cli.ElabCmd.buildElabArtifacts src "<frontend-ixck>" .ixonEnv seedPrelude false false false)
      match env? with
      | some env => pure env
      | none     => throw (IO.userError "ix elab built no environment")
  IO.ofExcept (Ixon.serEnv ixonEnv)

/-- `ixck check` on `bytes`, strict: every declaration, or with `.only labels` the declarations
    `ixck check --consts labels` selects. A run-level refusal is an error, never a verdict. -/
def checkBytes (bytes : ByteArray) (selection : _root_.Ix.Cli.CheckLeanTargets.Selection := .all) :
    IO CheckReport := do
  let cfg : CheckCfg := { workers := 2, silent := true, progressMs := 0, slowMs := 0 }
  let prepared ← IO.ofExcept ((← prepareInput bytes).mapError DriverError.message)
  IO.ofExcept ((← runPrepared prepared cfg selection).mapError DriverError.message)

/-- IxCK's result for the declaration `label`, which must be a subject exactly once. -/
def subject (r : CheckReport) (label : String) : IO _root_.Ix.Cli.CheckLeanTargets.TargetResult :=
  match r.targets.filter (·.target.label == label) with
  | #[t] => pure t
  | hits => throw (IO.userError
      s!"{label}: {hits.size} IxCK subjects, expected 1 (subjects: {r.targets.map (·.target.label)})")

/-- `label` has `outcome`, with `reasonPart` in the reason. -/
def expectOutcome (r : CheckReport) (label outcome : String) (reasonPart : String := "") : IO Unit := do
  let t ← subject r label
  ensure (t.outcome == outcome && (reasonPart.isEmpty || (t.reason.splitOn reasonPart).length > 1))
    s!"{label}: expected {outcome} {reasonPart}, IxCK said {t.outcome}: {t.reason}"

/-- `axiomLabel` is declined as a non-standard axiom and `dependent` is blocked on its record. -/
def expectDeclinedAxiom (r : CheckReport) (axiomLabel dependent : String) : IO Unit := do
  expectOutcome r axiomLabel "decline" "non-standard axiom"
  let ax ← subject r axiomLabel
  expectOutcome r dependent "blocked" (toString ax.target.address)

/-- The elaborator's output for a prelude-free module passes every per-declaration check. The
    artifact carries no role binding (`ix elab` attaches none), so the run is a partial check:
    the whole-artifact admission does not run and the exit status says so. -/
def acceptsCleanModule : IO Unit := do
  let r ← checkBytes (← elabOutBytes cleanSrc false)
  for l in cleanLabels do expectOutcome r l "accept"
  ensure (r.targets.size == cleanLabels.length && r.failures.isEmpty && !r.hasReject)
    s!"clean module: unexpected subjects or failures {r.failures}"
  ensure (!r.bound && r.artifactAdmission.isNone && runExit r true == exitPartial)
    s!"clean module: expected the partial-check exit {exitPartial}, got {runExit r true}"

/-- Must-reject: one user axiom added to the clean module. -/
def declinesUserAxiom : IO Unit := do
  let r ← checkBytes (← elabOutBytes userAxiomSrc false)
  expectDeclinedAxiom r "extra" "useExtra"
  for l in cleanLabels do expectOutcome r l "accept"
  ensure (r.failures.size == 2 && !r.hasReject && runExit r true == exitUnsupported)
    s!"user axiom: expected exit {exitUnsupported} with two failing subjects, got {runExit r true}: {r.failures}"

/-- Must-reject: a definition that uses an axiom the prelude seeds (`Nat.add`). Prelude-seeded,
    so checked with `--consts Nat.add,addOne` (see the section note): `Nat.add` is declined as a
    non-standard axiom and `addOne` is blocked on `Nat.add`'s record. -/
def declinesPreludeAxiom : IO Unit := do
  let r ← checkBytes (← elabOutBytes preludeAxiomSrc true) (.only #["Nat.add", "addOne"])
  expectDeclinedAxiom r "Nat.add" "addOne"
  ensure (r.targets.size == 2 && r.failures.size == 2)
    s!"prelude axiom: expected exactly the two selected subjects, both failing: {r.failures}"

/-- Must-reject: the decision oracle.
    * Unused (no prelude, oracle on): its axiom is the only declined subject of the clean module.
    * Used in a term (no prelude): `byOracle`, whose statement names no constant, is blocked on
      the oracle axiom's record, and nothing else fails.
    * Used by `norm_num` over the prelude (`--consts two_pow_lt`, see the section note): the
      theorem is not accepted and the declined oracle axiom is in its checked closure. Its
      blocked reason is the prelude's `LE | LT` axiom record, so this part does not by itself
      show that the oracle blocks a theorem; the term case does.
    * By default the `norm_num` theorem does not elaborate at all, so no environment exists. -/
def declinesDecisionOracle : IO Unit := do
  let unused ← checkBytes (← elabOutBytes cleanSrc false (oracle := true))
  expectOutcome unused "_Ix.decideCert" "decline" "non-standard axiom"
  for l in cleanLabels do expectOutcome unused l "accept"
  ensure (unused.failures.size == 1 && runExit unused true == exitUnsupported)
    s!"oracle, unused: expected exit {exitUnsupported} with one failing subject, got {runExit unused true}: {unused.failures}"
  let oracleAddr := (← subject unused "_Ix.decideCert").target.address
  let inTerm ← checkBytes (← elabOutBytes oracleTermSrc false (oracle := true))
  expectDeclinedAxiom inTerm "_Ix.decideCert" "byOracle"
  for l in cleanLabels do expectOutcome inTerm l "accept"
  ensure (inTerm.failures.size == 2 && !inTerm.hasReject && runExit inTerm true == exitUnsupported)
    s!"oracle, used in a term: expected exit {exitUnsupported} with two failing subjects, got {runExit inTerm true}: {inTerm.failures}"
  let byNormNum ← checkBytes (← elabOutBytes oracleSrc true (oracle := true)) (.only #["two_pow_lt"])
  let thm ← subject byNormNum "two_pow_lt"
  ensure (byNormNum.targets.size == 1 && !success thm.outcome)
    s!"oracle, used by norm_num: IxCK said {thm.outcome} for a theorem closed with _Ix.decideCert"
  ensure (byNormNum.rows.any fun row => row.address == oracleAddr && row.outcome == "decline")
    "oracle, used by norm_num: the declined oracle axiom is not in the theorem's checked closure"
  match Ix.Cli.ElabCmd.buildElabArtifacts oracleSrc "<frontend-ixck>" .ixonEnv true false false false with
  | .ok _    => throw (IO.userError "default ix elab built an environment for an oracle-only goal")
  | .error _ => pure ()

end Tests.Ix.Frontend.Ixck

/-- Frontend output through IxCK (`IxTests frontend-ixck`). -/
def Tests.Ix.Frontend.ixckSuite : LSpec.Spec := do
  it "ix elab output for a prelude-free module: every declaration accepted, partial check (no role binding)" do
    let _ ← Tests.Ix.Frontend.Ixck.acceptsCleanModule
  it "must-reject: a user axiom is declined and its dependent blocked" do
    let _ ← Tests.Ix.Frontend.Ixck.declinesUserAxiom
  it "must-reject: a seeded prelude axiom (Nat.add) is declined and its dependent blocked" do
    let _ ← Tests.Ix.Frontend.Ixck.declinesPreludeAxiom
  it "must-reject: the decision oracle axiom _Ix.decideCert is declined, used or not, and blocks a theorem closed with it" do
    let _ ← Tests.Ix.Frontend.Ixck.declinesDecisionOracle

/-! ## LSpec v3 Test Suite & Compile-Time Verification -/

def Tests.Ix.Frontend.suite : LSpec.Spec := do
  itBool "1. Pure Parser (commands, operators, #hash imports, map)" testParserBasic
  itBool "2. Substructural @[...] mode contracts (@[unique], @[erased], @[once], @[borrowed], let @[borrow])" testSubstructuralContracts
  itBool "3. Order-free & mutual-free declarations via Tarjan SCC" testOrderFreeAndMutualFree
  itBool "4. In-elaborator constructor canonicalization & tie-breaking" testConstructorCanonicalization
  itBool "5. Surgery-free AuxDecls & structure projections" testAuxDeclsAndStructures
  itBool "6. Structural recursion (recOn), tactics & String/Nat acceleration" testStructuralRecursionAndTactics
  itBool "6b. Pure Tactic Engine (induction, rw, cases, combinators, simp)" testPureTacticEngine
  itBool "7. Programmable module import mapping & ElabClaim verification" testImportMapAndElabClaim
  itBool "8. Kernel-level reduction of parseSource, buildModuleIndex & elabModuleSyntax"
    (kernelParseCheck && kernelScopeCheck && kernelElabCheck)
  itBool "9. Fermat's Last Theorem proposition (flt_pinned & FermatLastTheorem, unhinted & hinted)"
    (kernelFltPropCheck && kernelFltHintedCheck && testFltPropositionElab)
  itBool "10. Advanced Frontend (where, let rec, auto-implicits, deriving, extends, @[simp], Coe, prefix/postfix)"
    testAdvancedFrontend
  itBool "11. IxVCS AST & Type-Aware Module Merge Engine (mergeSource2, mergeSource3, #merge, proof irrelevance)"
    testIxVCSMergeEngine
  itBool "12. Wave 1 Mathlib Tactics (calc, rcases, obtain, rintro, Iff rw/simp, suffices, subst, by_cases, by_contra, use)"
    testWave1MathlibTactics
  itBool "13. Wave 2 Surface Idioms & Declarative Macros (∃, bounded ∀/∃, dite, ·, nested ⟨...⟩, spread, notation, macro_rules)"
    testWave2SurfaceAndMacros
  itBool "14. Wave 3 Decision Procedures (norm_num, ring, omega) & Tactic ElabHints Verification"
    testWave3DecisionAndHints
  itBool "15. Tracks A-C (Format Round-Trip, Multi-Module DAG & .ixe Hydration, Certified Compiler Bridge)"
    testTracksABCD
  itBool "16. N-3: 256-bit BN254 hex & 200-bit binary literals + Sym.ofNat exactness"
    testN3LargeLiterals
  itBool "17. CorePure & monadic soundness: unassigned .mvar refusal (theorem bogus : False := by done / _)"
    testCorePureSoundness
  itBool "18. CorePure & monadic safety modifiers (unsafe/partial preservation & invalid modifier refusal)"
    testSafetyModifiers
  itBool "19. E3: Canonical wire codec (LEB128 >= 2^119, overlong refusal, strict UTF-8, DataValue.ofSyntax)"
    testE3WireCodec
  itBool "20. E7: Unified canonical syntax hash & AssumptionTree-rooted hashIxonEnv"
    testE7UnifiedHashes
  itBool "21. E2: Fail-closed circuit entrypoints (verifyParse/Elab/ElabStx) & verifyElabClaimPure"
    testE2FailClosed
  itBool "22. CorePure-vs-monadic elaboration agreement (hashAlphaEnvHost & hashExportsHost)"
    testCorePureMonadicParity
  itBool "23. E12-lite Ixon v5 serializer, AssumptionTree root parity, & ElabCmd round-trip"
    testE12LiteAndElabCmd
  itBool "23b. ix elab kernel notes: the emitted environment's axioms (the prelude's 20) and the missing role binding"
    testElabKernelNotes
  itBool "24. Red-team soundness, >64-command fuel, & E12-lite fail-closed hardening"
    testRedTeamHardening
  itBool "24b. leftover universe level metavariables are refused by both elaborators, never defaulted to 0"
    testLeftoverLevelMVars

run_meta do
  unless testParserBasic do
    throwError "testParserBasic failed"
  unless testSubstructuralContracts do
    throwError "testSubstructuralContracts failed"
  unless testOrderFreeAndMutualFree do
    throwError "testOrderFreeAndMutualFree failed"
  unless testConstructorCanonicalization do
    throwError "testConstructorCanonicalization failed"
  unless testAuxDeclsAndStructures do
    throwError "testAuxDeclsAndStructures failed"
  unless testStructuralRecursionAndTactics do
    throwError "testStructuralRecursionAndTactics failed"
  match testPureTacticEngineResult with
  | .ok true => pure ()
  | .ok false => throwError "testPureTacticEngine returned false"
  | .error msg => throwError s!"testPureTacticEngine failed: {msg}"
  match testAdvancedFrontendResult with
  | .ok true => pure ()
  | .ok false => throwError "testAdvancedFrontend returned false"
  | .error msg => throwError s!"testAdvancedFrontend failed: {msg}"
  match testIxVCSMergeEngineResult with
  | .ok true => pure ()
  | .ok false => throwError "testIxVCSMergeEngine returned false"
  | .error msg => throwError s!"testIxVCSMergeEngine failed: {msg}"
  match testWave1MathlibTacticsResult with
  | .ok true => pure ()
  | .ok false => throwError "testWave1MathlibTactics returned false"
  | .error msg => throwError s!"testWave1MathlibTactics failed: {msg}"
  match testWave2SurfaceAndMacrosResult with
  | .ok true => pure ()
  | .ok false => throwError "testWave2SurfaceAndMacros returned false"
  | .error msg => throwError s!"testWave2SurfaceAndMacros failed: {msg}"
  match testWave3DecisionAndHintsResult with
  | .ok true => pure ()
  | .ok false => throwError "testWave3DecisionAndHints returned false"
  | .error msg => throwError s!"testWave3DecisionAndHints failed: {msg}"
  match testTracksABCDResult with
  | .ok true => pure ()
  | .ok false => throwError "testTracksABCD returned false"
  | .error msg => throwError s!"testTracksABCD failed: {msg}"
  unless testImportMapAndElabClaim do
    throwError "testImportMapAndElabClaim failed"
  unless testFltPropositionElab do
    throwError "testFltPropositionElab failed"
  match testN3LargeLiteralsResult with
  | .ok true => pure ()
  | .ok false => throwError "testN3LargeLiterals returned false"
  | .error msg => throwError s!"testN3LargeLiterals failed: {msg}"
  match testCorePureSoundnessResult with
  | .ok true => pure ()
  | .ok false => throwError "testCorePureSoundness returned false"
  | .error msg => throwError s!"testCorePureSoundness failed: {msg}"
  match testSafetyModifiersResult with
  | .ok true => pure ()
  | .ok false => throwError "testSafetyModifiers returned false"
  | .error msg => throwError s!"testSafetyModifiers failed: {msg}"
  match testE3WireCodecResult with
  | .ok true => pure ()
  | .ok false => throwError "testE3WireCodec returned false"
  | .error msg => throwError s!"testE3WireCodec failed: {msg}"
  match testE7UnifiedHashesResult with
  | .ok true => pure ()
  | .ok false => throwError "testE7UnifiedHashes returned false"
  | .error msg => throwError s!"testE7UnifiedHashes failed: {msg}"
  match testE2FailClosedResult with
  | .ok true => pure ()
  | .ok false => throwError "testE2FailClosed returned false"
  | .error msg => throwError s!"testE2FailClosed failed: {msg}"
  match testCorePureMonadicParityResult with
  | .ok true => pure ()
  | .ok false => throwError "testCorePureMonadicParity returned false"
  | .error msg => throwError s!"testCorePureMonadicParity failed: {msg}"
  match testE12LiteAndElabCmdResult with
  | .ok true => pure ()
  | .ok false => throwError "testE12LiteAndElabCmd returned false"
  | .error msg => throwError s!"testE12LiteAndElabCmd failed: {msg}"
  match testElabKernelNotesResult with
  | .ok true => pure ()
  | .ok false => throwError "testElabKernelNotes returned false"
  | .error msg => throwError s!"testElabKernelNotes failed: {msg}"
  match testRedTeamHardeningResult with
  | .ok true => pure ()
  | .ok false => throwError "testRedTeamHardening returned false"
  | .error msg => throwError s!"testRedTeamHardening failed: {msg}"
  match testLeftoverLevelMVarsResult with
  | .ok true => pure ()
  | .ok false => throwError "testLeftoverLevelMVars returned false"
  | .error msg => throwError s!"testLeftoverLevelMVars failed: {msg}"
  let env ← Lean.getEnv
  let (gateOk, gateSummary) := checkClosureCertification env
  IO.println gateSummary
  unless gateOk do
    throwError "Closure Certification Gate failed!"
  IO.println "✓ All 24 Ix.Frontend test suites + Step 1 Closure Certification Gate passed!"
