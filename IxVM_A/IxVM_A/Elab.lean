import Aiur.Modules.Emit
import IxVM_A.Field
import Aiur.Library.U32.Goldilocks
import Aiur.Library.U64
import Aiur.Library.List
import Aiur.Library.Field
import Aiur.Library.Blake2b512
import Aiur.Library.List.Word
import Aiur.Library.Option
import Blake3.Rust
import IxVM_A.Source.Bytes
import IxVM_A.Source.B2M16
import IxVM_A.Source.RBTreeMap
import IxVM_A.Source.Ixon
import IxVM_A.Source.KernelTypes
import IxVM_A.Source.KernelLevels
import IxVM_A.Source.KernelRoles
import IxVM_A.Source.KernelInfer
import IxVM_A.Source.KernelGuard
import IxVM_A.Source.KernelClaim
import IxVM_A.Source.IxByteStream
import IxVM_A.Source.IxonSerialize
import IxVM_A.Source.IxonDeserialize
import IxVM_A.Source.KernelKlimbs
import IxVM_A.Source.KernelNatPrim
import IxVM_A.Source.Convert
import IxVM_A.Source.Ingress
import IxVM_A.Source.KernelSubst
import IxVM_A.Source.KernelRoleSpec
import IxVM_A.Source.KernelWhnf
import IxVM_A.Source.KernelInferOnly
import IxVM_A.Source.KernelDefEq
import IxVM_A.Source.KernelCheck
import IxVM_A.Source.KernelModeled
import IxVM_A.Source.IxVMCompat
import IxVM_A.Source.KernelEval
import IxVM_A.Source.IxVM

/-! The IxVM program elaborator. Imported DSL declarations are resolved as one
program, then emitted once as the public definitions used by execution and proofs. -/

namespace IxVM_A.Elab
open Lean Elab Command
open Aiur

/-- Explicit composition order, stable across import ordering. -/
def moduleNames : List Name := [
  `IxVM_A.Bytes, `IxVM_A.B2M16,
  `IxVM_A.RBTreeMap, `IxVM_A.Ixon, `IxVM_A.KernelTypes, `IxVM_A.KernelLevels, `IxVM_A.KernelRoles,
  `IxVM_A.KernelInfer, `IxVM_A.KernelGuard, `IxVM_A.KernelClaim, `IxVM_A.IxByteStream, `IxVM_A.IxonSerialize,
  `IxVM_A.IxonDeserialize, `IxVM_A.KernelKlimbs, `IxVM_A.KernelNatPrim, `IxVM_A.Convert,
  `IxVM_A.Ingress, `IxVM_A.KernelSubst, `IxVM_A.KernelRoleSpec, `IxVM_A.KernelWhnf,
  `IxVM_A.KernelInferOnly, `IxVM_A.KernelDefEq, `IxVM_A.KernelCheck, `IxVM_A.KernelModeled, `IxVM_A.IxVMCompat,
  `IxVM_A.KernelEval, `IxVM_A.Entry]

theorem u64_compatible : Library.U64.Compatible F :=
  Library.U64.compatible_of_charP F Library.U32.Goldilocks.modulus (by decide)

mutual
/-- Rewrite surface `ptr_eq(a, b)` calls into the typed `.builtin .ptrEq [a, b]` AST node
before module template checking and specialization (zero changes to `Aiur/**`). -/
def rewritePtrEqExpr : Generic.Expr Nat → Generic.Expr Nat
  | .literal v => .literal v
  | .var x => .var x
  | .global n t => .global n t
  | .tuple xs => .tuple (rewritePtrEqList xs)
  | .array xs => .array (rewritePtrEqList xs)
  | .repeat v n => .repeat (rewritePtrEqExpr v) n
  | .index v i => .index (rewritePtrEqExpr v) i
  | .slice v a b => .slice (rewritePtrEqExpr v) a b
  | .construct n ts c xs => .construct n ts c (rewritePtrEqList xs)
  | .constructAs ps t c xs => .constructAs ps t c (rewritePtrEqList xs)
  | .record h xs => .record h (rewritePtrEqList xs)
  | .member v f => .member (rewritePtrEqExpr v) f
  | .update ps xs => .update ps (rewritePtrEqList xs)
  | .builtin op xs => .builtin op (rewritePtrEqList xs)
  | .project v i => .project (rewritePtrEqExpr v) i
  | .letValue p v b => .letValue p (rewritePtrEqExpr v) (rewritePtrEqExpr b)
  | .store v => .store (rewritePtrEqExpr v)
  | .load v => .load (rewritePtrEqExpr v)
  | .hint t k ch => .hint t (rewritePtrEqExpr k) ch
  | .neg v => .neg (rewritePtrEqExpr v)
  | .binary op l r => .binary op (rewritePtrEqExpr l) (rewritePtrEqExpr r)
  | .call "ptr_eq" none [a, b] => .builtin .ptrEq [rewritePtrEqExpr a, rewritePtrEqExpr b]
  | .call n ts xs => .call n ts (rewritePtrEqList xs)
  | .matchValue s arms => .matchValue (rewritePtrEqExpr s) (rewritePtrEqArms arms)
  | .control k b => .control k (rewritePtrEqExpr b)

def rewritePtrEqList : List (Generic.Expr Nat) → List (Generic.Expr Nat)
  | [] => []
  | x :: xs => rewritePtrEqExpr x :: rewritePtrEqList xs

def rewritePtrEqArms : List (Generic.Pattern Nat × Generic.Expr Nat) →
    List (Generic.Pattern Nat × Generic.Expr Nat)
  | [] => []
  | (p, b) :: rest => (p, rewritePtrEqExpr b) :: rewritePtrEqArms rest
end

def rewritePtrEqProgram (p : Modules.Program Nat) : Modules.Program Nat :=
  { p with
    modules := p.modules.map fun m =>
      match m.body with
      | .definitions d =>
        { m with
          body := .definitions { d with
            program := { d.program with
              functions := d.program.functions.map fun f =>
                { f with body := rewritePtrEqExpr f.body } } } }
      | .alias _ => m }

/-- Reconstruct compiler input from imported declaration metadata. -/
def moduleProgram (env : Lean.Environment) : Except String (Modules.Program F) := do
  let source := rewritePtrEqProgram (← Modules.declaredModules env moduleNames)
  let libraries := Library.U32.templates
    |>.append Library.U64.declarations
    |>.append Library.List.declarations
    |>.append Library.Field.declarations
    |>.append Library.Blake2b512.declarations
    |>.append Library.List.Word.declarations
    |>.append Library.Option.declarations
  Modules.checkTemplates (libraries.append source)
  return Library.U32.Goldilocks.program
    |>.append (Library.U64.specialize F u64_compatible)
    |>.append (Library.List.declarations.toField F)
    |>.append (Library.Field.declarations.toField F)
    |>.append (Library.Blake2b512.declarations.toField F)
    |>.append (Library.List.Word.declarations.toField F)
    |>.append (Library.Option.declarations.toField F)
    |>.append (source.toField F)

/-- Library functions use their qualified Aiur names; the entry module's Lean
namespace is `Entry` to distinguish it from the enclosing `IxVM_A` namespace. -/
def functionName (symbol : String) : Name :=
  let parts := match symbol.splitOn "::" with
    | "IxVM" :: rest => "Entry" :: rest
    | parts => parts
  parts.foldl Name.str `IxVM_A


private def hexDigest (text : String) : String :=
  String.join ((Blake3.Rust.hash text.toUTF8).val.toList.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    String.ofList (if digits.length < 2 then '0' :: digits else digits))

elab "#ixvm_program" : command => Modules.Frontend.uncounted do
  let input ← ofExcept (moduleProgram (← getEnv))
  let (world, _) ← ofExcept (Modules.collect input ["IxVM::verify_claim"])
  let assembly ← ofExcept (Modules.assemble input world)
  -- Resolve functions using table types. Static.lean proves the validity of
  -- the real rows from their generator, without embedding half a million rows.
  let headers := { assembly.program with
    tables := assembly.program.tables.map fun t => { t with rows := [] } }
  let source ← ofExcept (Generic.prepare headers)
  ofExcept (source.checkEntry "IxVM::verify_claim")
  let quoteField ← liftTermElabM (Modules.numeralQuoter (mkConst ``IxVM_A.F) (fun x : F => x.val))
  letI := quoteField
  Modules.emitProgram (mkConst ``IxVM_A.F) `IxVM_A functionName source.program (mkConst `IxVM_A.genericTables)
  liftCoreM <| addAndCompile (.defnDecl {
    name := `IxVM_A.programDigest, levelParams := [], type := mkConst ``String,
    value := toExpr (hexDigest (reprStr input)), hints := .regular 0, safety := .safe })
  liftCoreM <| enableRealizationsForConst `IxVM_A.programDigest

end IxVM_A.Elab
