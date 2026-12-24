import Aiur.Generic.Observe
import Aiur.HeapMono

set_option autoImplicit false

/-! # Oracle-parameterized observed source evaluation

A generalization of `Aiur.Generic.SourceSemantics.ObsFn` in which calls to functions
selected by `isOracle : String → Bool` are discharged by an oracle relation
`O : OracleSpec F α` rather than stepping into their source definitions, while every
derivation tracks a trace `log : List α` of oracle-emitted entries alongside the
recorded call list `calls : List (Call F)`.

* `ObsExprG`, `ObsArgsG`, `ObsFnG`, `ObsExitG`, `ObsArgsExitG` mirror `ObsExpr`,
  `ObsArgs`, `ObsFn`, `ObsExit`, `ObsArgsExit` constructor for constructor, appending
  a trailing `log : List α` index (`[]` on leaves, `log₁ ++ log₂` on binary rules).
* `ObsFnG` distinguishes non-oracle functions (`intro`, `returned`, guarded by
  `isOracle name = false`) from oracle functions (`oracle`, guarded by
  `isOracle name = true`, recording `calls = []` and `log` produced by `O`).
* `ObsExprG.call` still records `⟨instanceName types name typeArgs, values, middle⟩`
  in `calls` and concatenates `log₁ ++ log₂`.
* `ObsFnG.toObsFn_of_no_oracle`, `ObsFnG.of_obsFn`, and `ObsFnG.toObsFn_empty` connect
  oracle-free derivations to `ObsFn` with `log = []`.
* `ObsFnG.mapLog`, `ObsFnG.mono`, `ObsFnG.heap_extends`, `ObsFnG.calls_observed`,
  `ObsFnG.call_observed`, `ObsFnG.strong_induction`, and `ObsFnG.oracle_inv` provide
  the structural lemmas used by refinement proofs. -/

namespace Aiur.Generic.SourceSemantics

/-- **An oracle specification**: relates an oracle function name, argument values,
and input heap to a return value, output heap, and emitted log entries. -/
abbrev OracleSpec (F α : Type) : Type :=
  String → List (SourceValue F) → Heap F → SourceValue F → Heap F → List α → Prop

variable {F : Type}

mutual
  /-- `ObsExpr` parameterized by an oracle predicate, oracle specification, and trailing log. -/
  inductive ObsExprG [Field F] [DecidableEq F] (world : World F) {α : Type}
      (isOracle : String → Bool) (O : OracleSpec F α) :
      Types → Environment F Nat → Expr F → Heap F → SourceValue F → Heap F →
        List (Call F) → List α → Prop where
    | block {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (body : ObsExprG world isOracle O types locals expr before result after calls log) :
        ObsExprG world isOracle O types locals (.control (.block label) expr)
          before result after calls log
    | blockExit {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (body : ObsExitG world isOracle O types locals expr before (.block label)
          result after calls log) :
        ObsExprG world isOracle O types locals (.control (.block label) expr)
          before result after calls log
    | literal {types : Types} {locals : Environment F Nat} {value : F} {heap : Heap F} :
        ObsExprG world isOracle O types locals (.literal value) heap (.field value) heap [] []
    | var {types : Types} {locals : Environment F Nat} {name : String} {value : SourceValue F}
        {heap : Heap F}
        (lookup : locals.find? (·.1 == name) = some (name, value)) :
        ObsExprG world isOracle O types locals (.var name) heap value heap [] []
    | global {types : Types} {locals : Environment F Nat} {name : String} {type : Ty}
        {pattern : Pattern F} {body : Expr F} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ObsExprG world isOracle O [] [] body before result after calls log) :
        ObsExprG world isOracle O types locals (.global name (some type))
          before result after calls log
    | tuple {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)} {log : List α}
        (items : ObsArgsG world isOracle O types locals exprs before values after calls log) :
        ObsExprG world isOracle O types locals (.tuple exprs)
          before (.tuple values) after calls log
    | array {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)} {log : List α}
        (items : ObsArgsG world isOracle O types locals exprs before values after calls log) :
        ObsExprG world isOracle O types locals (.array exprs)
          before (.tuple values) after calls log
    | «repeat» {types : Types} {locals : Environment F Nat} {expr : Expr F} {length : Nat}
        {before after : Heap F} {input : SourceValue F} {calls : List (Call F)} {log : List α}
        (value : ObsExprG world isOracle O types locals expr before input after calls log) :
        ObsExprG world isOracle O types locals (.repeat expr length)
          before (.tuple (List.replicate length input)) after calls log
    | index {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExprG world isOracle O types locals expr before input after calls log)
        (projected : projectValue input index = .ok result) :
        ObsExprG world isOracle O types locals (.index expr index)
          before result after calls log
    | slice {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {start : Nat} {stop : Option Nat} {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExprG world isOracle O types locals expr before input after calls log)
        (sliced : sliceValue input start stop = .ok result) :
        ObsExprG world isOracle O types locals (.slice expr start stop)
          before result after calls log
    | builtin {types : Types} {locals : Environment F Nat} {operation : Builtin}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (items : ObsArgsG world isOracle O types locals exprs before values after calls log)
        (applied : Builtin.rec (motive := fun _ => Prop)
          (fun t => (Builtin.ascribe t).apply values = .ok result)
          (fun l => (Builtin.debug l).apply values = .ok result)
          (fun a => (Builtin.assertEq a).apply values = .ok result)
          (Builtin.ptrEqEval after values result)
          operation) :
        ObsExprG world isOracle O types locals (.builtin operation exprs)
          before result after calls log
    | update {types : Types} {locals : Environment F Nat} {paths : List UpdatePath}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (items : ObsArgsG world isOracle O types locals exprs before values after calls log)
        (updated : Update.value types paths values = .ok result) :
        ObsExprG world isOracle O types locals (.update paths exprs)
          before result after calls log
    | record {types : Types} {locals : Environment F Nat} {head : RecordHead}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)} {log : List α}
        (items : ObsArgsG world isOracle O types locals exprs before values after calls log) :
        ObsExprG world isOracle O types locals (.record head exprs) before
          (.construct (constructorName types head.type) structConstructor
            (head.order values (.tuple []))) after calls log
    | member {types : Types} {locals : Environment F Nat} {expr : Expr F} {field : FieldRef}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExprG world isOracle O types locals expr before input after calls log)
        (projected : memberValue types field input = .ok result) :
        ObsExprG world isOracle O types locals (.member expr field)
          before result after calls log
    | construct {types : Types} {locals : Environment F Nat} {name : String}
        {args : Option (List Ty)} {ctor : String} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)} {log : List α}
        (items : ObsArgsG world isOracle O types locals exprs before values after calls log) :
        ObsExprG world isOracle O types locals (.construct name args ctor exprs) before
          (.construct (instanceName types name args) ctor values) after calls log
    | constructAs {types : Types} {locals : Environment F Nat} {params : List String}
        {t : Ty} {ctor : String} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)} {log : List α}
        (items : ObsArgsG world isOracle O types locals exprs before values after calls log) :
        ObsExprG world isOracle O types locals (.constructAs params t ctor exprs) before
          (.construct (constructorName types t) ctor values) after calls log
    | project {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExprG world isOracle O types locals expr before input after calls log)
        (projected : projectValue input index = .ok result) :
        ObsExprG world isOracle O types locals (.project expr index)
          before result after calls log
    | letValue {types : Types} {locals bindings : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {before middle after : Heap F} {input result : SourceValue F}
        {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (value : ObsExprG world isOracle O types locals expr before input middle calls₁ log₁)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ObsExprG world isOracle O types (bindings ++ locals) rest
          middle result after calls₂ log₂) :
        ObsExprG world isOracle O types locals (.letValue pattern expr rest)
          before result after (calls₁ ++ calls₂) (log₁ ++ log₂)
    | store {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before middle : Heap F} {input : SourceValue F} {calls : List (Call F)} {log : List α}
        (value : ObsExprG world isOracle O types locals expr before input middle calls log) :
        ObsExprG world isOracle O types locals (.store expr)
          before (.ptr input.type middle.length) (middle ++ [input]) calls log
    | load {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (pointer : ObsExprG world isOracle O types locals expr before input after calls log)
        (loaded : loadValue after input = .ok result) :
        ObsExprG world isOracle O types locals (.load expr) before result after calls log
    | hint {types : Types} {locals : Environment F Nat} {t : Ty} {expr : Expr F}
        {channel : String} {before after : Heap F} {input : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (key : ObsExprG world isOracle O types locals expr before input after calls log)
        {value : Constant F} (typed : world.typed (t.subst types).toCore value = true) :
        ObsExprG world isOracle O types locals (.hint t expr channel)
          before value.toValue after calls log
    | neg {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExprG world isOracle O types locals expr before input after calls log)
        (operation : evalNeg input = .ok result) :
        ObsExprG world isOracle O types locals (.neg expr) before result after calls log
    | binary {types : Types} {locals : Environment F Nat} {op : BinOp} {lhs rhs : Expr F}
        {before middle after : Heap F} {x y result : SourceValue F}
        {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (left : ObsExprG world isOracle O types locals lhs before x middle calls₁ log₁)
        (right : ObsExprG world isOracle O types locals rhs middle y after calls₂ log₂)
        (operation : evalBinOp op x y = .ok result) :
        ObsExprG world isOracle O types locals (.binary op lhs rhs)
          before result after (calls₁ ++ calls₂) (log₁ ++ log₂)
    | call {types : Types} {locals : Environment F Nat} {name : String}
        {typeArgs : Option (List Ty)} {args : List (Expr F)}
        {before middle after : Heap F} {values : List (SourceValue F)} {result : SourceValue F}
        {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (arguments : ObsArgsG world isOracle O types locals args before values middle calls₁ log₁)
        (callee : ObsFnG world isOracle O (instanceName types name typeArgs)
          values middle result after calls₂ log₂) :
        ObsExprG world isOracle O types locals (.call name typeArgs args) before result after
          (calls₁ ++ ⟨instanceName types name typeArgs, values, middle⟩ :: calls₂) (log₁ ++ log₂)
    | matchValue {types : Types} {locals bindings : Environment F Nat} {expr body : Expr F}
        {arms : List (Pattern F × Expr F)} {before middle after : Heap F}
        {input result : SourceValue F} {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (value : ObsExprG world isOracle O types locals expr before input middle calls₁ log₁)
        (selected : selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ObsExprG world isOracle O types (bindings ++ locals) body
          middle result after calls₂ log₂) :
        ObsExprG world isOracle O types locals (.matchValue expr arms)
          before result after (calls₁ ++ calls₂) (log₁ ++ log₂)

  /-- `ObsArgs` parameterized by an oracle predicate, oracle specification, and trailing log. -/
  inductive ObsArgsG [Field F] [DecidableEq F] (world : World F) {α : Type}
      (isOracle : String → Bool) (O : OracleSpec F α) :
      Types → Environment F Nat → List (Expr F) → Heap F → List (SourceValue F) → Heap F →
        List (Call F) → List α → Prop where
    | nil {types : Types} {locals : Environment F Nat} {heap : Heap F} :
        ObsArgsG world isOracle O types locals [] heap [] heap [] []
    | cons {types : Types} {locals : Environment F Nat} {expr : Expr F} {exprs : List (Expr F)}
        {before middle after : Heap F} {value : SourceValue F} {values : List (SourceValue F)}
        {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (head : ObsExprG world isOracle O types locals expr before value middle calls₁ log₁)
        (tail : ObsArgsG world isOracle O types locals exprs middle values after calls₂ log₂) :
        ObsArgsG world isOracle O types locals (expr :: exprs)
          before (value :: values) after (calls₁ ++ calls₂) (log₁ ++ log₂)

  /-- `ObsFn` parameterized by an oracle predicate, oracle specification, and trailing log. -/
  inductive ObsFnG [Field F] [DecidableEq F] (world : World F) {α : Type}
      (isOracle : String → Bool) (O : OracleSpec F α) :
      String → List (SourceValue F) → Heap F → SourceValue F → Heap F →
        List (Call F) → List α → Prop where
    | intro {name : String} {args : List (SourceValue F)} {types : Types}
        {locals : Environment F Nat} {expr : Expr F} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (notOracle : isOracle name = false)
        (prepared : world.prepare name args = .ok (types, locals, expr))
        (body : ObsExprG world isOracle O types locals expr before result after calls log) :
        ObsFnG world isOracle O name args before result after calls log
    | returned {name : String} {args : List (SourceValue F)} {types : Types}
        {locals : Environment F Nat} {expr : Expr F} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (notOracle : isOracle name = false)
        (prepared : world.prepare name args = .ok (types, locals, expr))
        (body : ObsExitG world isOracle O types locals expr before .function
          result after calls log) :
        ObsFnG world isOracle O name args before result after calls log
    | oracle {name : String} {args : List (SourceValue F)} {before after : Heap F}
        {result : SourceValue F} {log : List α}
        (oracle : isOracle name = true)
        (spec : O name args before result after log) :
        ObsFnG world isOracle O name args before result after [] log

  /-- `ObsExit` parameterized by an oracle predicate, oracle specification, and trailing log. -/
  inductive ObsExitG [Field F] [DecidableEq F] (world : World F) {α : Type}
      (isOracle : String → Bool) (O : OracleSpec F α) :
      Types → Environment F Nat → Expr F → Heap F → ExitTarget → SourceValue F → Heap F →
        List (Call F) → List α → Prop where
    | exit {types : Types} {locals : Environment F Nat} {expr : Expr F} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (value : ObsExprG world isOracle O types locals expr before result after calls log) :
        ObsExitG world isOracle O types locals (.control (.exit target) expr)
          before target result after calls log
    | exitPayload {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {outer target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.control (.exit outer) expr)
          before target result after calls log
    | fromBlock {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (different : target ≠ .block label)
        (body : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.control (.block label) expr)
          before target result after calls log
    | fromGlobal {types : Types} {locals : Environment F Nat} {name : String} {type : Ty}
        {pattern : Pattern F} {body : Expr F} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ObsExitG world isOracle O [] [] body before target result after calls log) :
        ObsExitG world isOracle O types locals (.global name (some type))
          before target result after calls log
    | fromTuple {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (items : ObsArgsExitG world isOracle O types locals exprs before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.tuple exprs)
          before target result after calls log
    | fromArray {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (items : ObsArgsExitG world isOracle O types locals exprs before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.array exprs)
          before target result after calls log
    | fromRepeat {types : Types} {locals : Environment F Nat} {expr : Expr F} {length : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.repeat expr length)
          before target result after calls log
    | fromIndex {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.index expr index)
          before target result after calls log
    | fromSlice {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {start : Nat} {stop : Option Nat} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.slice expr start stop)
          before target result after calls log
    | fromBuiltin {types : Types} {locals : Environment F Nat} {operation : Builtin}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (items : ObsArgsExitG world isOracle O types locals exprs before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.builtin operation exprs)
          before target result after calls log
    | fromUpdate {types : Types} {locals : Environment F Nat} {paths : List UpdatePath}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (items : ObsArgsExitG world isOracle O types locals exprs before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.update paths exprs)
          before target result after calls log
    | fromRecord {types : Types} {locals : Environment F Nat} {head : RecordHead}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (items : ObsArgsExitG world isOracle O types locals exprs before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.record head exprs)
          before target result after calls log
    | fromMember {types : Types} {locals : Environment F Nat} {expr : Expr F} {field : FieldRef}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.member expr field)
          before target result after calls log
    | fromConstruct {types : Types} {locals : Environment F Nat} {name : String}
        {args : Option (List Ty)} {ctor : String} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (items : ObsArgsExitG world isOracle O types locals exprs before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.construct name args ctor exprs)
          before target result after calls log
    | fromConstructAs {types : Types} {locals : Environment F Nat} {params : List String}
        {t : Ty} {ctor : String} {exprs : List (Expr F)} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (items : ObsArgsExitG world isOracle O types locals exprs before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.constructAs params t ctor exprs)
          before target result after calls log
    | fromProject {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.project expr index)
          before target result after calls log
    | fromLetValue {types : Types} {locals : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.letValue pattern expr rest)
          before target result after calls log
    | letBody {types : Types} {locals bindings : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {target : ExitTarget} {before middle after : Heap F}
        {input result : SourceValue F} {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (value : ObsExprG world isOracle O types locals expr before input middle calls₁ log₁)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ObsExitG world isOracle O types (bindings ++ locals) rest middle target
          result after calls₂ log₂) :
        ObsExitG world isOracle O types locals (.letValue pattern expr rest)
          before target result after (calls₁ ++ calls₂) (log₁ ++ log₂)
    | fromStore {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.store expr)
          before target result after calls log
    | fromLoad {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.load expr)
          before target result after calls log
    | fromHint {types : Types} {locals : Environment F Nat} {t : Ty} {expr : Expr F}
        {channel : String} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.hint t expr channel)
          before target result after calls log
    | fromNeg {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.neg expr)
          before target result after calls log
    | binaryLeft {types : Types} {locals : Environment F Nat} {op : BinOp} {left right : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals left before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.binary op left right)
          before target result after calls log
    | binaryRight {types : Types} {locals : Environment F Nat} {op : BinOp} {lhs rhs : Expr F}
        {target : ExitTarget} {before middle after : Heap F} {input result : SourceValue F}
        {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (left : ObsExprG world isOracle O types locals lhs before input middle calls₁ log₁)
        (right : ObsExitG world isOracle O types locals rhs middle target
          result after calls₂ log₂) :
        ObsExitG world isOracle O types locals (.binary op lhs rhs)
          before target result after (calls₁ ++ calls₂) (log₁ ++ log₂)
    | fromCall {types : Types} {locals : Environment F Nat} {name : String}
        {typeArgs : Option (List Ty)} {args : List (Expr F)} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (arguments : ObsArgsExitG world isOracle O types locals args before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.call name typeArgs args)
          before target result after calls log
    | fromMatchValue {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {arms : List (Pattern F × Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsExitG world isOracle O types locals (.matchValue expr arms)
          before target result after calls log
    | matchBody {types : Types} {locals bindings : Environment F Nat} {expr body : Expr F}
        {arms : List (Pattern F × Expr F)} {target : ExitTarget} {before middle after : Heap F}
        {input result : SourceValue F} {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (value : ObsExprG world isOracle O types locals expr before input middle calls₁ log₁)
        (selected : selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ObsExitG world isOracle O types (bindings ++ locals) body middle target
          result after calls₂ log₂) :
        ObsExitG world isOracle O types locals (.matchValue expr arms)
          before target result after (calls₁ ++ calls₂) (log₁ ++ log₂)

  /-- `ObsArgsExit` parameterized by an oracle predicate, oracle specification, and log. -/
  inductive ObsArgsExitG [Field F] [DecidableEq F] (world : World F) {α : Type}
      (isOracle : String → Bool) (O : OracleSpec F α) :
      Types → Environment F Nat → List (Expr F) → Heap F → ExitTarget → SourceValue F → Heap F →
        List (Call F) → List α → Prop where
    | head {types : Types} {locals : Environment F Nat} {expr : Expr F} {rest : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)} {log : List α}
        (value : ObsExitG world isOracle O types locals expr before target
          result after calls log) :
        ObsArgsExitG world isOracle O types locals (expr :: rest)
          before target result after calls log
    | tail {types : Types} {locals : Environment F Nat} {expr : Expr F} {rest : List (Expr F)}
        {target : ExitTarget} {before middle after : Heap F} {value result : SourceValue F}
        {calls₁ calls₂ : List (Call F)} {log₁ log₂ : List α}
        (head : ObsExprG world isOracle O types locals expr before value middle calls₁ log₁)
        (tail : ObsArgsExitG world isOracle O types locals rest middle target
          result after calls₂ log₂) :
        ObsArgsExitG world isOracle O types locals (expr :: rest)
          before target result after (calls₁ ++ calls₂) (log₁ ++ log₂)
end

variable [Field F] [DecidableEq F] {world : World F}

/-! ## Bridge theorems -/

/-- Inverting an `ObsFnG` derivation whose root is designated as an oracle. -/
theorem ObsFnG.oracle_inv {α : Type} {isOracle : String → Bool} {O : OracleSpec F α}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (horacle : isOracle name = true)
    (h : ObsFnG world isOracle O name args before result after calls log) :
    calls = [] ∧ O name args before result after log := by
  cases h with
  | intro hno _ _ | returned hno _ _ => rw [horacle] at hno; cases hno
  | oracle _ spec => exact ⟨rfl, spec⟩

/-- Functoriality of `ObsFnG` in the log element type `f : α → β`. -/
theorem ObsFnG.mapLog {α β : Type} (f : α → β) {isOracle : String → Bool}
    {O₁ : OracleSpec F α} {O₂ : OracleSpec F β}
    (hmap : ∀ n a b r a' l, O₁ n a b r a' l → O₂ n a b r a' (l.map f))
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (h : ObsFnG world isOracle O₁ name args before result after calls log) :
    ObsFnG world isOracle O₂ name args before result after calls (log.map f) := by
  induction h using ObsFnG.rec
    (motive_1 := fun types locals expr before result after cs lg _ =>
      ObsExprG world isOracle O₂ types locals expr before result after cs (lg.map f))
    (motive_2 := fun types locals exprs before values after cs lg _ =>
      ObsArgsG world isOracle O₂ types locals exprs before values after cs (lg.map f))
    (motive_4 := fun types locals expr before target result after cs lg _ =>
      ObsExitG world isOracle O₂ types locals expr before target result after cs (lg.map f))
    (motive_5 := fun types locals exprs before target result after cs lg _ =>
      ObsArgsExitG world isOracle O₂ types locals exprs before target result after cs (lg.map f))
    with
  | block _ ih => exact .block ih
  | blockExit _ ih => exact .blockExit ih
  | literal => exact .literal
  | var lookup => exact .var lookup
  | global lookup interpreted _ ih => exact .global lookup interpreted ih
  | tuple _ ih => exact .tuple ih
  | array _ ih => exact .array ih
  | «repeat» _ ih => exact .«repeat» ih
  | index _ projected ih => exact .index ih projected
  | slice _ sliced ih => exact .slice ih sliced
  | builtin _ applied ih => exact .builtin ih applied
  | update _ updated ih => exact .update ih updated
  | record _ ih => exact .record ih
  | member _ projected ih => exact .member ih projected
  | construct _ ih => exact .construct ih
  | constructAs _ ih => exact .constructAs ih
  | project _ projected ih => exact .project ih projected
  | letValue _ matched _ ih₁ ih₂ => rw [List.map_append]; exact .letValue ih₁ matched ih₂
  | store _ ih => exact .store ih
  | load _ loaded ih => exact .load ih loaded
  | hint _ typed ih => exact .hint ih typed
  | neg _ operation ih => exact .neg ih operation
  | binary _ _ operation ih₁ ih₂ => rw [List.map_append]; exact .binary ih₁ ih₂ operation
  | call _ _ ih₁ ih₂ => rw [List.map_append]; exact .call ih₁ ih₂
  | matchValue _ selected _ ih₁ ih₂ => rw [List.map_append]; exact .matchValue ih₁ selected ih₂
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => rw [List.map_append]; exact .cons ih₁ ih₂
  | intro hno prepared _ ih => exact .intro hno prepared ih
  | returned hno prepared _ ih => exact .returned hno prepared ih
  | oracle ho spec => exact .oracle ho (hmap _ _ _ _ _ _ spec)
  | exit _ ih => exact .exit ih
  | exitPayload _ ih => exact .exitPayload ih
  | fromBlock different _ ih => exact .fromBlock different ih
  | fromGlobal lookup interpreted _ ih => exact .fromGlobal lookup interpreted ih
  | fromTuple _ ih => exact .fromTuple ih
  | fromArray _ ih => exact .fromArray ih
  | fromRepeat _ ih => exact .fromRepeat ih
  | fromIndex _ ih => exact .fromIndex ih
  | fromSlice _ ih => exact .fromSlice ih
  | fromBuiltin _ ih => exact .fromBuiltin ih
  | fromUpdate _ ih => exact .fromUpdate ih
  | fromRecord _ ih => exact .fromRecord ih
  | fromMember _ ih => exact .fromMember ih
  | fromConstruct _ ih => exact .fromConstruct ih
  | fromConstructAs _ ih => exact .fromConstructAs ih
  | fromProject _ ih => exact .fromProject ih
  | fromLetValue _ ih => exact .fromLetValue ih
  | letBody _ matched _ ih₁ ih₂ => rw [List.map_append]; exact .letBody ih₁ matched ih₂
  | fromStore _ ih => exact .fromStore ih
  | fromLoad _ ih => exact .fromLoad ih
  | fromHint _ ih => exact .fromHint ih
  | fromNeg _ ih => exact .fromNeg ih
  | binaryLeft _ ih => exact .binaryLeft ih
  | binaryRight _ _ ih₁ ih₂ => rw [List.map_append]; exact .binaryRight ih₁ ih₂
  | fromCall _ ih => exact .fromCall ih
  | fromMatchValue _ ih => exact .fromMatchValue ih
  | matchBody _ selected _ ih₁ ih₂ => rw [List.map_append]; exact .matchBody ih₁ selected ih₂
  | head _ ih => exact .head ih
  | tail _ _ ih₁ ih₂ => rw [List.map_append]; exact .tail ih₁ ih₂

/-- Monotonicity of `ObsFnG` in the oracle specification. -/
theorem ObsFnG.mono {α : Type} {isOracle : String → Bool} {O₁ O₂ : OracleSpec F α}
    (hmono : ∀ n a b r a' l, O₁ n a b r a' l → O₂ n a b r a' l)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (h : ObsFnG world isOracle O₁ name args before result after calls log) :
    ObsFnG world isOracle O₂ name args before result after calls log := by
  simpa only [List.map_id] using h.mapLog id fun n a b r a' l ho => by
    simpa only [List.map_id] using hmono n a b r a' l ho

/-- An `ObsFnG` derivation whose root and recorded calls are all non-oracles is an ordinary
`ObsFn` derivation with an empty log. -/
theorem ObsFnG.toObsFn_of_no_oracle {α : Type} {isOracle : String → Bool}
    {O : OracleSpec F α} {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} {log : List α}
    (h : ObsFnG world isOracle O name args before result after calls log) :
    isOracle name = false → (∀ c ∈ calls, isOracle c.name = false) →
    ObsFn world name args before result after calls ∧ log = [] := by
  induction h using ObsFnG.rec
    (motive_1 := fun types locals expr before result after cs lg _ =>
      (∀ c ∈ cs, isOracle c.name = false) →
        ObsExpr world types locals expr before result after cs ∧ lg = [])
    (motive_2 := fun types locals exprs before values after cs lg _ =>
      (∀ c ∈ cs, isOracle c.name = false) →
        ObsArgs world types locals exprs before values after cs ∧ lg = [])
    (motive_4 := fun types locals expr before target result after cs lg _ =>
      (∀ c ∈ cs, isOracle c.name = false) →
        ObsExit world types locals expr before target result after cs ∧ lg = [])
    (motive_5 := fun types locals exprs before target result after cs lg _ =>
      (∀ c ∈ cs, isOracle c.name = false) →
        ObsArgsExit world types locals exprs before target result after cs ∧ lg = [])
    with
  | block _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.block d, rfl⟩
  | blockExit _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.blockExit d, rfl⟩
  | literal => exact ⟨.literal, rfl⟩
  | var lookup => exact ⟨.var lookup, rfl⟩
  | global lookup interpreted _ ih =>
      rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.global lookup interpreted d, rfl⟩
  | tuple _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.tuple d, rfl⟩
  | array _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.array d, rfl⟩
  | «repeat» _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.«repeat» d, rfl⟩
  | index _ projected ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.index d projected, rfl⟩
  | slice _ sliced ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.slice d sliced, rfl⟩
  | builtin _ applied ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.builtin d applied, rfl⟩
  | update _ updated ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.update d updated, rfl⟩
  | record _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.record d, rfl⟩
  | member _ projected ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.member d projected, rfl⟩
  | construct _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.construct d, rfl⟩
  | constructAs _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.constructAs d, rfl⟩
  | project _ projected ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.project d projected, rfl⟩
  | letValue _ matched _ ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨d₂, rfl⟩ := ih₂ fun c h => hc c (List.mem_append_right _ h)
      exact ⟨.letValue d₁ matched d₂, rfl⟩
  | store _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.store d, rfl⟩
  | load _ loaded ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.load d loaded, rfl⟩
  | hint _ typed ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.hint d typed, rfl⟩
  | neg _ operation ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.neg d operation, rfl⟩
  | binary _ _ operation ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨d₂, rfl⟩ := ih₂ fun c h => hc c (List.mem_append_right _ h)
      exact ⟨.binary d₁ d₂ operation, rfl⟩
  | call _ _ ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      have hcallee : isOracle _ = false :=
        hc _ (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨d₂, rfl⟩ := ih₂ hcallee fun c h =>
        hc c (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      exact ⟨.call d₁ d₂, rfl⟩
  | matchValue _ selected _ ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨d₂, rfl⟩ := ih₂ fun c h => hc c (List.mem_append_right _ h)
      exact ⟨.matchValue d₁ selected d₂, rfl⟩
  | nil => exact ⟨.nil, rfl⟩
  | cons _ _ ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨d₂, rfl⟩ := ih₂ fun c h => hc c (List.mem_append_right _ h)
      exact ⟨.cons d₁ d₂, rfl⟩
  | intro _ prepared _ ih =>
      intro _ hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.intro prepared d, rfl⟩
  | returned _ prepared _ ih =>
      intro _ hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.returned prepared d, rfl⟩
  | oracle ho _ => intro hroot _; rw [ho] at hroot; cases hroot
  | exit _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.exit d, rfl⟩
  | exitPayload _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.exitPayload d, rfl⟩
  | fromBlock different _ ih =>
      rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromBlock different d, rfl⟩
  | fromGlobal lookup interpreted _ ih =>
      rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromGlobal lookup interpreted d, rfl⟩
  | fromTuple _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromTuple d, rfl⟩
  | fromArray _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromArray d, rfl⟩
  | fromRepeat _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromRepeat d, rfl⟩
  | fromIndex _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromIndex d, rfl⟩
  | fromSlice _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromSlice d, rfl⟩
  | fromBuiltin _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromBuiltin d, rfl⟩
  | fromUpdate _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromUpdate d, rfl⟩
  | fromRecord _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromRecord d, rfl⟩
  | fromMember _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromMember d, rfl⟩
  | fromConstruct _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromConstruct d, rfl⟩
  | fromConstructAs _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromConstructAs d, rfl⟩
  | fromProject _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromProject d, rfl⟩
  | fromLetValue _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromLetValue d, rfl⟩
  | letBody _ matched _ ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨d₂, rfl⟩ := ih₂ fun c h => hc c (List.mem_append_right _ h)
      exact ⟨.letBody d₁ matched d₂, rfl⟩
  | fromStore _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromStore d, rfl⟩
  | fromLoad _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromLoad d, rfl⟩
  | fromHint _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromHint d, rfl⟩
  | fromNeg _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromNeg d, rfl⟩
  | binaryLeft _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.binaryLeft d, rfl⟩
  | binaryRight _ _ ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨d₂, rfl⟩ := ih₂ fun c h => hc c (List.mem_append_right _ h)
      exact ⟨.binaryRight d₁ d₂, rfl⟩
  | fromCall _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromCall d, rfl⟩
  | fromMatchValue _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.fromMatchValue d, rfl⟩
  | matchBody _ selected _ ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨d₂, rfl⟩ := ih₂ fun c h => hc c (List.mem_append_right _ h)
      exact ⟨.matchBody d₁ selected d₂, rfl⟩
  | head _ ih => rename_i hc; obtain ⟨d, rfl⟩ := ih hc; exact ⟨.head d, rfl⟩
  | tail _ _ ih₁ ih₂ =>
      rename_i hc
      obtain ⟨d₁, rfl⟩ := ih₁ fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨d₂, rfl⟩ := ih₂ fun c h => hc c (List.mem_append_right _ h)
      exact ⟨.tail d₁ d₂, rfl⟩

/-- Lifting an `ObsFn` derivation with no oracle calls into `ObsFnG` with an empty log. -/
theorem ObsFnG.of_obsFn {α : Type} {isOracle : String → Bool}
    {O : OracleSpec F α} {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFn world name args before result after calls) :
    isOracle name = false → (∀ c ∈ calls, isOracle c.name = false) →
    ObsFnG world isOracle O name args before result after calls [] := by
  induction h using ObsFn.rec
    (motive_1 := fun types locals expr before result after cs _ =>
      (∀ c ∈ cs, isOracle c.name = false) →
        ObsExprG world isOracle O types locals expr before result after cs [])
    (motive_2 := fun types locals exprs before values after cs _ =>
      (∀ c ∈ cs, isOracle c.name = false) →
        ObsArgsG world isOracle O types locals exprs before values after cs [])
    (motive_4 := fun types locals expr before target result after cs _ =>
      (∀ c ∈ cs, isOracle c.name = false) →
        ObsExitG world isOracle O types locals expr before target result after cs [])
    (motive_5 := fun types locals exprs before target result after cs _ =>
      (∀ c ∈ cs, isOracle c.name = false) →
        ObsArgsExitG world isOracle O types locals exprs before target result after cs [])
    with
  | block _ ih => rename_i hc; exact .block (ih hc)
  | blockExit _ ih => rename_i hc; exact .blockExit (ih hc)
  | literal => exact .literal
  | var lookup => exact .var lookup
  | global lookup interpreted _ ih => rename_i hc; exact .global lookup interpreted (ih hc)
  | tuple _ ih => rename_i hc; exact .tuple (ih hc)
  | array _ ih => rename_i hc; exact .array (ih hc)
  | «repeat» _ ih => rename_i hc; exact .«repeat» (ih hc)
  | index _ projected ih => rename_i hc; exact .index (ih hc) projected
  | slice _ sliced ih => rename_i hc; exact .slice (ih hc) sliced
  | builtin _ applied ih => rename_i hc; exact .builtin (ih hc) applied
  | update _ updated ih => rename_i hc; exact .update (ih hc) updated
  | record _ ih => rename_i hc; exact .record (ih hc)
  | member _ projected ih => rename_i hc; exact .member (ih hc) projected
  | construct _ ih => rename_i hc; exact .construct (ih hc)
  | constructAs _ ih => rename_i hc; exact .constructAs (ih hc)
  | project _ projected ih => rename_i hc; exact .project (ih hc) projected
  | letValue _ matched _ ih₁ ih₂ =>
      rename_i hc
      exact .letValue (ih₁ fun c h => hc c (List.mem_append_left _ h)) matched
        (ih₂ fun c h => hc c (List.mem_append_right _ h))
  | store _ ih => rename_i hc; exact .store (ih hc)
  | load _ loaded ih => rename_i hc; exact .load (ih hc) loaded
  | hint _ typed ih => rename_i hc; exact .hint (ih hc) typed
  | neg _ operation ih => rename_i hc; exact .neg (ih hc) operation
  | binary _ _ operation ih₁ ih₂ =>
      rename_i hc
      exact .binary (ih₁ fun c h => hc c (List.mem_append_left _ h))
        (ih₂ fun c h => hc c (List.mem_append_right _ h)) operation
  | call _ _ ih₁ ih₂ =>
      rename_i hc
      exact .call (ih₁ fun c h => hc c (List.mem_append_left _ h))
        (ih₂ (hc _ (List.mem_append_right _ List.mem_cons_self))
          fun c h => hc c (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  | matchValue _ selected _ ih₁ ih₂ =>
      rename_i hc
      exact .matchValue (ih₁ fun c h => hc c (List.mem_append_left _ h)) selected
        (ih₂ fun c h => hc c (List.mem_append_right _ h))
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ =>
      rename_i hc
      exact .cons (ih₁ fun c h => hc c (List.mem_append_left _ h))
        (ih₂ fun c h => hc c (List.mem_append_right _ h))
  | intro prepared _ ih => exact fun hroot hc => .intro hroot prepared (ih hc)
  | returned prepared _ ih => exact fun hroot hc => .returned hroot prepared (ih hc)
  | exit _ ih => rename_i hc; exact .exit (ih hc)
  | exitPayload _ ih => rename_i hc; exact .exitPayload (ih hc)
  | fromBlock different _ ih => rename_i hc; exact .fromBlock different (ih hc)
  | fromGlobal lookup interpreted _ ih => rename_i hc; exact .fromGlobal lookup interpreted (ih hc)
  | fromTuple _ ih => rename_i hc; exact .fromTuple (ih hc)
  | fromArray _ ih => rename_i hc; exact .fromArray (ih hc)
  | fromRepeat _ ih => rename_i hc; exact .fromRepeat (ih hc)
  | fromIndex _ ih => rename_i hc; exact .fromIndex (ih hc)
  | fromSlice _ ih => rename_i hc; exact .fromSlice (ih hc)
  | fromBuiltin _ ih => rename_i hc; exact .fromBuiltin (ih hc)
  | fromUpdate _ ih => rename_i hc; exact .fromUpdate (ih hc)
  | fromRecord _ ih => rename_i hc; exact .fromRecord (ih hc)
  | fromMember _ ih => rename_i hc; exact .fromMember (ih hc)
  | fromConstruct _ ih => rename_i hc; exact .fromConstruct (ih hc)
  | fromConstructAs _ ih => rename_i hc; exact .fromConstructAs (ih hc)
  | fromProject _ ih => rename_i hc; exact .fromProject (ih hc)
  | fromLetValue _ ih => rename_i hc; exact .fromLetValue (ih hc)
  | letBody _ matched _ ih₁ ih₂ =>
      rename_i hc
      exact .letBody (ih₁ fun c h => hc c (List.mem_append_left _ h)) matched
        (ih₂ fun c h => hc c (List.mem_append_right _ h))
  | fromStore _ ih => rename_i hc; exact .fromStore (ih hc)
  | fromLoad _ ih => rename_i hc; exact .fromLoad (ih hc)
  | fromHint _ ih => rename_i hc; exact .fromHint (ih hc)
  | fromNeg _ ih => rename_i hc; exact .fromNeg (ih hc)
  | binaryLeft _ ih => rename_i hc; exact .binaryLeft (ih hc)
  | binaryRight _ _ ih₁ ih₂ =>
      rename_i hc
      exact .binaryRight (ih₁ fun c h => hc c (List.mem_append_left _ h))
        (ih₂ fun c h => hc c (List.mem_append_right _ h))
  | fromCall _ ih => rename_i hc; exact .fromCall (ih hc)
  | fromMatchValue _ ih => rename_i hc; exact .fromMatchValue (ih hc)
  | matchBody _ selected _ ih₁ ih₂ =>
      rename_i hc
      exact .matchBody (ih₁ fun c h => hc c (List.mem_append_left _ h)) selected
        (ih₂ fun c h => hc c (List.mem_append_right _ h))
  | head _ ih => rename_i hc; exact .head (ih hc)
  | tail _ _ ih₁ ih₂ =>
      rename_i hc
      exact .tail (ih₁ fun c h => hc c (List.mem_append_left _ h))
        (ih₂ fun c h => hc c (List.mem_append_right _ h))

/-- When `isOracle` is everywhere `false`, `ObsFnG` reduces to `ObsFn` with an empty log. -/
theorem ObsFnG.toObsFn_empty {α : Type} {O : OracleSpec F α}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (h : ObsFnG world (fun _ => false) O name args before result after calls log) :
    ObsFn world name args before result after calls ∧ log = [] :=
  h.toObsFn_of_no_oracle rfl fun _ _ => rfl

/-- Heap monotonicity for `ObsFnG`, assuming every oracle step extends the heap. -/
theorem ObsFnG.heap_extends {α : Type} {isOracle : String → Bool} {O : OracleSpec F α}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (h : ObsFnG world isOracle O name args before result after calls log)
    (horacle : ∀ n a b r a' l, isOracle n = true → O n a b r a' l → Heap.Extends b a') :
    Heap.Extends before after := by
  induction h using ObsFnG.rec
    (motive_1 := fun _ _ _ before _ after _ _ _ => Heap.Extends before after)
    (motive_2 := fun _ _ _ before _ after _ _ _ => Heap.Extends before after)
    (motive_4 := fun _ _ _ before _ _ after _ _ _ => Heap.Extends before after)
    (motive_5 := fun _ _ _ before _ _ after _ _ _ => Heap.Extends before after) with
  | literal | var | nil => exact Heap.Extends.refl _
  | oracle ho spec => exact horacle _ _ _ _ _ _ ho spec
  | block _ ih
  | blockExit _ ih
  | global _ _ _ ih
  | tuple _ ih
  | array _ ih
  | «repeat» _ ih
  | index _ _ ih
  | slice _ _ ih
  | builtin _ _ ih
  | update _ _ ih
  | record _ ih
  | member _ _ ih
  | construct _ ih
  | constructAs _ ih
  | project _ _ ih
  | load _ _ ih
  | hint _ _ ih
  | neg _ _ ih
  | intro _ _ _ ih
  | returned _ _ _ ih
  | exit _ ih
  | exitPayload _ ih
  | fromBlock _ _ ih
  | fromGlobal _ _ _ ih
  | fromTuple _ ih
  | fromArray _ ih
  | fromRepeat _ ih
  | fromIndex _ ih
  | fromSlice _ ih
  | fromBuiltin _ ih
  | fromUpdate _ ih
  | fromRecord _ ih
  | fromMember _ ih
  | fromConstruct _ ih
  | fromConstructAs _ ih
  | fromProject _ ih
  | fromLetValue _ ih
  | fromStore _ ih
  | fromLoad _ ih
  | fromHint _ ih
  | fromNeg _ ih
  | binaryLeft _ ih
  | fromCall _ ih
  | fromMatchValue _ ih
  | head _ ih => exact ih
  | letValue _ _ _ ih₁ ih₂
  | binary _ _ _ ih₁ ih₂
  | call _ _ ih₁ ih₂
  | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂
  | letBody _ _ _ ih₁ ih₂
  | binaryRight _ _ ih₁ ih₂
  | matchBody _ _ _ ih₁ ih₂
  | tail _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | store _ ih => exact ih.trans (Heap.Extends.snoc _ _)

/-! ## Recovering observed subcalls -/

/-- Every recorded call in `calls` admits an `ObsFnG` sub-derivation whose child calls form a
strict sublist (with `call :: children` a sublist of `calls`) and whose log is an infix of `log`. -/
def CallsObservedG (world : World F) {α : Type} (isOracle : String → Bool) (O : OracleSpec F α)
    (calls : List (Call F)) (log : List α) : Prop :=
  ∀ call ∈ calls, ∃ result after children log',
    ObsFnG world isOracle O call.name call.args call.heap result after children log' ∧
    children.length < calls.length ∧
    (call :: children).Sublist calls ∧
    log' <:+: log

theorem CallsObservedG.append {α : Type} {isOracle : String → Bool} {O : OracleSpec F α}
    {left right : List (Call F)} {log₁ log₂ : List α}
    (hl : CallsObservedG world isOracle O left log₁)
    (hr : CallsObservedG world isOracle O right log₂) :
    CallsObservedG world isOracle O (left ++ right) (log₁ ++ log₂) := by
  intro call member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨result, after, children, log', observed, hlen, hsub, pfx, sfx, hlog⟩ := hl call member
    refine ⟨result, after, children, log', observed, by simp [List.length_append]; omega,
      hsub.trans (List.sublist_append_left left right), pfx, sfx ++ log₂, ?_⟩
    simpa [List.append_assoc] using congrArg (· ++ log₂) hlog
  · obtain ⟨result, after, children, log', observed, hlen, hsub, pfx, sfx, hlog⟩ := hr call member
    refine ⟨result, after, children, log', observed, by simp [List.length_append]; omega,
      hsub.trans (List.sublist_append_right left right), log₁ ++ pfx, sfx, ?_⟩
    simpa [List.append_assoc] using congrArg (log₁ ++ ·) hlog

/-- Every call recorded by an `ObsFnG` derivation has an observed `ObsFnG` sub-derivation. -/
theorem ObsFnG.calls_observed {α : Type} {isOracle : String → Bool} {O : OracleSpec F α}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (observed : ObsFnG world isOracle O name args before result after calls log) :
    CallsObservedG world isOracle O calls log := by
  induction observed using ObsFnG.rec
    (motive_1 := fun _ _ _ _ _ _ cs lg _ => CallsObservedG world isOracle O cs lg)
    (motive_2 := fun _ _ _ _ _ _ cs lg _ => CallsObservedG world isOracle O cs lg)
    (motive_4 := fun _ _ _ _ _ _ _ cs lg _ => CallsObservedG world isOracle O cs lg)
    (motive_5 := fun _ _ _ _ _ _ _ cs lg _ => CallsObservedG world isOracle O cs lg) with
  | literal | var | nil | oracle => intro call member; cases member
  | block _ ih
  | blockExit _ ih
  | global _ _ _ ih
  | tuple _ ih
  | array _ ih
  | «repeat» _ ih
  | index _ _ ih
  | slice _ _ ih
  | builtin _ _ ih
  | update _ _ ih
  | record _ ih
  | member _ _ ih
  | construct _ ih
  | constructAs _ ih
  | project _ _ ih
  | load _ _ ih
  | hint _ _ ih
  | neg _ _ ih
  | intro _ _ _ ih
  | returned _ _ _ ih
  | exit _ ih
  | exitPayload _ ih
  | fromBlock _ _ ih
  | fromGlobal _ _ _ ih
  | fromTuple _ ih
  | fromArray _ ih
  | fromRepeat _ ih
  | fromIndex _ ih
  | fromSlice _ ih
  | fromBuiltin _ ih
  | fromUpdate _ ih
  | fromRecord _ ih
  | fromMember _ ih
  | fromConstruct _ ih
  | fromConstructAs _ ih
  | fromProject _ ih
  | fromLetValue _ ih
  | fromStore _ ih
  | fromLoad _ ih
  | fromHint _ ih
  | fromNeg _ ih
  | binaryLeft _ ih
  | fromCall _ ih
  | fromMatchValue _ ih
  | head _ ih
  | store _ ih => exact ih
  | letValue _ _ _ ih₁ ih₂
  | binary _ _ _ ih₁ ih₂
  | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂
  | letBody _ _ _ ih₁ ih₂
  | binaryRight _ _ ih₁ ih₂
  | matchBody _ _ _ ih₁ ih₂
  | tail _ _ ih₁ ih₂ => exact ih₁.append ih₂
  | call _ callee ih₁ ih₂ =>
      apply ih₁.append
      intro call member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, _, _, _, callee, by simp, List.Sublist.refl _, List.infix_rfl⟩
      · obtain ⟨result, after, children, log', sub, hlen, hsub, hlog⟩ := ih₂ call member
        exact ⟨result, after, children, log', sub, by simp; omega, hsub.cons _, hlog⟩

/-- Recover an `ObsFnG` sub-derivation at a recorded call's exact name, arguments, and input
heap, with strictly fewer child calls (`call :: children` a sublist of `calls`) and a log that
is an infix of `log`. -/
theorem ObsFnG.call_observed {α : Type} {isOracle : String → Bool} {O : OracleSpec F α}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (observed : ObsFnG world isOracle O name args before result after calls log)
    {call : Call F} (member : call ∈ calls) :
    ∃ value heap children log',
      ObsFnG world isOracle O call.name call.args call.heap value heap children log' ∧
      children.length < calls.length ∧
      (call :: children).Sublist calls ∧
      log' <:+: log :=
  observed.calls_observed call member

/-! ## Strong induction on call-list length -/

/-- **Strong induction on the size of `ObsFnG` derivations**, measured by `calls.length`. -/
theorem ObsFnG.strong_induction {α : Type} {isOracle : String → Bool} {O : OracleSpec F α}
    (P : String → List (SourceValue F) → Heap F → SourceValue F → Heap F →
      List (Call F) → List α → Prop)
    (step : ∀ n args b v a cs lg, ObsFnG world isOracle O n args b v a cs lg →
      (∀ n' args' b' v' a' cs' lg', cs'.length < cs.length →
        ObsFnG world isOracle O n' args' b' v' a' cs' lg' →
        P n' args' b' v' a' cs' lg') →
      P n args b v a cs lg) :
    ∀ n args b v a cs lg, ObsFnG world isOracle O n args b v a cs lg →
      P n args b v a cs lg := by
  have key : ∀ N n args b v a cs lg, cs.length ≤ N →
      ObsFnG world isOracle O n args b v a cs lg → P n args b v a cs lg := by
    intro N
    induction N with
    | zero =>
        intro n args b v a cs lg hle ev
        exact step _ _ _ _ _ _ _ ev (fun _ _ _ _ _ cs' _ hlt _ => absurd hlt (by omega))
    | succ N ih =>
        intro n args b v a cs lg hle ev
        exact step _ _ _ _ _ _ _ ev (fun n' args' b' v' a' cs' lg' hlt ev' =>
          ih n' args' b' v' a' cs' lg' (by omega) ev')
  exact fun n args b v a cs lg ev => key _ n args b v a cs lg (Nat.le_refl _) ev

end Aiur.Generic.SourceSemantics
