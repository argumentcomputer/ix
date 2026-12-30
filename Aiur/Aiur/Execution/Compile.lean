import Aiur.Execution.Bytecode
import Aiur.Runtime
import Aiur.Generic.Specialize
import Aiur.Generic.Circuit
import Aiur.Inlining.Program
import Aiur.Modules.Link

namespace Aiur.Execution

namespace Compiler

abbrev Value := WireValue Register
abbrev Locals := List (String × Value)

structure State (F : Type) where
  registers : Nat := 0
  code : Array (Instruction F) := #[]

abbrev Build (F : Type) := StateT (State F) (Except String)

def need (value : Option α) (message : String) : Except String α :=
  match value with | some x => .ok x | none => .error message

def emit (instruction : Instruction F) : Build F Nat := fun state =>
  match state with
  | ⟨registers, code⟩ =>
      let pc := code.size
      .ok (pc, ⟨registers, code.push instruction⟩)

def patch (pc : Nat) (instruction : Instruction F) : Build F Unit := fun state =>
  match state with
  | ⟨registers, code⟩ =>
      if pc ≥ code.size then .error "invalid bytecode patch"
      else .ok ((), ⟨registers, code.set! pc instruction⟩)

private def currentPc : Build F Nat := fun state =>
  .ok (state.code.size, state)

def fresh (type : Ty) (decls : Declarations) : Build F Value := fun state =>
  match (decls.layout type).mapError reprStr with
  | .error e => .error e
  | .ok layout =>
      match state with
      | ⟨registers, code⟩ =>
          .ok (⟨type, (List.range layout.width).map (registers + ·)⟩, ⟨registers + layout.width, code⟩)

def scalar (value : Value) : Except String Register :=
  match value.words with
  | [word] => return word
  | _ => throw "expected one execution register"

def split (decls : Declarations) : List Ty → List Register → Except String (List Value)
  | [], [] => return []
  | type :: types, words => do
      let layout ← (decls.layout type).mapError reprStr
      if words.length < layout.width then throw "short execution value"
      return ⟨type, words.take layout.width⟩ :: (← split decls types (words.drop layout.width))
  | [], _ :: _ => throw "long execution value"

mutual
  def pattern [NatCast F] (decls : Declarations) (pat : Pattern F) (value : Value) :
      Except String (List (Register × F) × Locals) := do
    match pat with
    | .wildcard => return ([], [])
    | .bind name => return ([], [(name, value)])
    | .literal constant => return ([(← scalar value, constant)], [])
    | .tuple items =>
        let .tuple types := value.type | throw "tuple pattern on non-tuple"
        patterns decls items (← split decls types value.words)
    | .construct name ctor args =>
        let some decl := decls.findEnum? name | throw s!"unknown enum {name}"
        let some constructor := decls.findConstructor? name ctor | throw s!"unknown constructor {ctor}"
        let layout ← (decls.layout (.tuple constructor.fields)).mapError reprStr
        let tagged := decl.constructors.length > 1
        let tests := if tagged then
          [(value.words.headD 0, (decl.constructors.findIdx (·.name == ctor) : F))]
          else []
        let payload := (value.words.drop (if tagged then 1 else 0)).take layout.width
        let (more, bindings) ← patterns decls args (← split decls constructor.fields payload)
        return (tests ++ more, bindings)
  termination_by sizeOf pat

  def patterns [NatCast F] (decls : Declarations) (pats : List (Pattern F))
      (values : List Value) : Except String (List (Register × F) × Locals) := do
    match pats, values with
    | [], [] => return ([], [])
    | pat :: pats, value :: values =>
        let (tests, bindings) ← pattern decls pat value
        let (rest, locals) ← patterns decls pats values
        return (tests ++ rest, bindings ++ locals)
    | _, _ => throw "execution pattern arity mismatch"
  termination_by sizeOf pats
end

def callable (program : Aiur.Program F) (name : String) : Except String Nat := do
  let names := program.functions.map (·.name) ++ program.maps.map (·.name)
  if !names.contains name then throw s!"unknown callable {name}"
  return names.idxOf name

mutual
  private def tyWidthWith (enumWidths : Std.HashMap String Nat) : Ty → Option Nat
    | .field | .ptr _ => some 1
    | .tuple items => tyListWidthWith enumWidths items 0
    | .enum name => enumWidths[name]?
  termination_by type => sizeOf type

  private def tyListWidthWith (enumWidths : Std.HashMap String Nat) : List Ty → Nat → Option Nat
    | [], acc => some acc
    | t :: ts, acc => do
        let w ← tyWidthWith enumWidths t
        tyListWidthWith enumWidths ts (acc + w)
  termination_by items _ => sizeOf items
end

private def computeEnumWidths (decls : Declarations) : Std.HashMap String Nat :=
  let rec pass (fuel : Nat) (widths : Std.HashMap String Nat) : Std.HashMap String Nat :=
    match fuel with
    | 0 => widths
    | fuel' + 1 =>
        let (next, changed) := decls.foldl (init := (widths, false)) fun (w, ch) decl =>
          if w.contains decl.name then (w, ch)
          else
            let ctorMax? := decl.constructors.foldlM (fun acc ctor => do
              let cw ← tyListWidthWith w ctor.fields 0
              return max acc cw) 0
            match ctorMax? with
            | some maxPayload =>
                let width := Layout.tagWidth decl.constructors.length + maxPayload
                (w.insert decl.name width, true)
            | none => (w, ch)
        if changed then pass fuel' next else next
  pass (decls.length + 1) {}

structure Ctx (F : Type) where
  program : Aiur.Program F
  sigMap : Std.HashMap String Signature
  callableMap : Std.HashMap String Nat
  enumMap : Std.HashMap String EnumDecl
  enumWidths : Std.HashMap String Nat

def Ctx.ofProgram (program : Aiur.Program F) : Ctx F :=
  let names := program.functions.map (·.name) ++ program.maps.map (·.name)
  let callableMap := names.zipIdx.foldr (fun (n, i) acc => acc.insert n i) {}
  let enumMap := program.enums.foldr (fun d acc => acc.insert d.name d) {}
  let enumWidths := computeEnumWidths program.enums
  { program, sigMap := signatureMap program, callableMap, enumMap, enumWidths }

def Ctx.callable (ctx : Ctx F) (name : String) : Except String Nat :=
  match ctx.callableMap[name]? with
  | some idx => .ok idx
  | none => throw s!"unknown callable {name}"

def Ctx.typeWidth (ctx : Ctx F) (type : Ty) : Except String Nat :=
  match tyWidthWith ctx.enumWidths type with
  | some w => .ok w
  | none => ((ctx.program.enums.layout type).mapError reprStr).map Layout.width

def freshCtx (type : Ty) (ctx : Ctx F) : Build F Value := fun state =>
  match ctx.typeWidth type with
  | .error e => .error e
  | .ok width =>
      match state with
      | ⟨registers, code⟩ =>
          .ok (⟨type, (List.range width).map (registers + ·)⟩, ⟨registers + width, code⟩)

def splitCtx (ctx : Ctx F) : List Ty → List Register → Except String (List Value)
  | [], [] => return []
  | type :: types, words => do
      let width ← ctx.typeWidth type
      if words.length < width then throw "short execution value"
      return ⟨type, words.take width⟩ :: (← splitCtx ctx types (words.drop width))
  | [], _ :: _ => throw "long execution value"

mutual
  def patternCtx [NatCast F] (ctx : Ctx F) (pat : Pattern F) (value : Value) :
      Except String (List (Register × F) × Locals) := do
    match pat with
    | .wildcard => return ([], [])
    | .bind name => return ([], [(name, value)])
    | .literal constant => return ([(← scalar value, constant)], [])
    | .tuple items =>
        let .tuple types := value.type | throw "tuple pattern on non-tuple"
        patternsCtx ctx items (← splitCtx ctx types value.words)
    | .construct name ctor args =>
        let some decl := ctx.enumMap[name]? | throw s!"unknown enum {name}"
        let some constructor := decl.constructors.find? (·.name == ctor)
          | throw s!"unknown constructor {ctor}"
        let width ← ctx.typeWidth (.tuple constructor.fields)
        let tagged := decl.constructors.length > 1
        let tests := if tagged then
          [(value.words.headD 0, (decl.constructors.findIdx (·.name == ctor) : F))]
          else []
        let payload := (value.words.drop (if tagged then 1 else 0)).take width
        let (more, bindings) ← patternsCtx ctx args (← splitCtx ctx constructor.fields payload)
        return (tests ++ more, bindings)
  termination_by sizeOf pat

  def patternsCtx [NatCast F] (ctx : Ctx F) (pats : List (Pattern F))
      (values : List Value) : Except String (List (Register × F) × Locals) := do
    match pats, values with
    | [], [] => return ([], [])
    | pat :: pats, value :: values =>
        let (tests, bindings) ← patternCtx ctx pat value
        let (rest, locals) ← patternsCtx ctx pats values
        return (tests ++ rest, bindings ++ locals)
    | _, _ => throw "execution pattern arity mismatch"
  termination_by sizeOf pats
end

mutual
  def expressionCtx [NatCast F] [Zero F] (ctx : Ctx F) (caller : String)
      (locals : Locals) (expr : Expr F) : Build F Value := do
    match expr with
    | .var name =>
        let some (_, value) := locals.find? (·.1 == name) | throw s!"unbound register {name}"
        return value
    | .literal constant =>
        let value ← freshCtx .field ctx
        let _ ← emit (.literal (← liftM (scalar value)) constant)
        return value
    | .tuple items => return WireValue.tuple (← expressionsCtx ctx caller locals items)
    | .construct name ctor args =>
        let values ← expressionsCtx ctx caller locals args
        let some decl := ctx.enumMap[name]? | throw s!"unknown enum {name}"
        let result ← freshCtx (.enum name) ctx
        let tagged := decl.constructors.length > 1
        let payload := values.flatMap (·.words)
        if tagged then
          let _ ← emit (.literal (← liftM (need result.words.head? "missing enum tag"))
            (decl.constructors.findIdx (·.name == ctor) : F))
        let dest := result.words.drop (if tagged then 1 else 0)
        let _ ← emit (.copy (dest.take payload.length) payload)
        for reg in dest.drop payload.length do let _ ← emit (.literal reg 0)
        return result
    | .project expr index =>
        let value ← expressionCtx ctx caller locals expr
        let .tuple types := value.type | throw "projection on non-tuple"
        let values ← liftM (splitCtx ctx types value.words)
        liftM (need values[index]? "projection out of bounds")
    | .letValue pat value body =>
        let value ← expressionCtx ctx caller locals value
        let (tests, bindings) ← liftM (patternCtx ctx pat value)
        let _ ← emit (.guard tests "let pattern mismatch")
        expressionCtx ctx caller (bindings ++ locals) body
    | .neg expr =>
        let value ← expressionCtx ctx caller locals expr
        let result ← freshCtx .field ctx
        let _ ← emit (.neg (← liftM (scalar result)) (← liftM (scalar value)))
        return result
    | .binary op left right =>
        let left ← expressionCtx ctx caller locals left
        let right ← expressionCtx ctx caller locals right
        let result ← freshCtx .field ctx
        let _ ← emit (.binary (← liftM (scalar result)) op (← liftM (scalar left)) (← liftM (scalar right)))
        return result
    | .assertEq message left right =>
        let left ← expressionCtx ctx caller locals left
        let right ← expressionCtx ctx caller locals right
        let _ ← emit (.assertEq left.words right.words message)
        return ⟨.tuple [], []⟩
    | .ptrEq left right =>
        let left ← expressionCtx ctx caller locals left
        let right ← expressionCtx ctx caller locals right
        let result ← freshCtx .field ctx
        let _ ← emit (.ptrEq (← liftM (scalar result)) (← liftM (scalar left)) (← liftM (scalar right)))
        return result
    | .call name args =>
        let some callee := ctx.sigMap[name]? | throw s!"unknown callable {name}"
        let values ← expressionsCtx ctx caller locals args
        let result ← freshCtx callee.result ctx
        let _ ← emit (.call (← liftM (ctx.callable name)) (values.flatMap (·.words)) result.words)
        return result
    | .store expr =>
        let value ← expressionCtx ctx caller locals expr
        let result ← freshCtx (.ptr value.type) ctx
        let _ ← emit (.store value.type value.words (← liftM (scalar result)))
        return result
    | .load expr =>
        let pointer ← expressionCtx ctx caller locals expr
        let .ptr target := pointer.type | throw "load on non-pointer"
        let result ← freshCtx target ctx
        let _ ← emit (.load target (← liftM (scalar pointer)) result.words)
        return result
    | .hint type key channel =>
        let key ← expressionCtx ctx caller locals key
        let result ← freshCtx type ctx
        let _ ← emit (.hint type key.type key.words result.words channel)
        return result
    | .matchValue scrutinee arms =>
        let value ← expressionCtx ctx caller locals scrutinee
        match arms with
        | [] => throw "empty match in execution compiler"
        | (pat0, body0) :: restArms =>
            let (tests0, bindings0) ← liftM (patternCtx ctx pat0 value)
            let branch0 ← emit (.branch tests0 0)
            let output0 ← expressionCtx ctx caller (bindings0 ++ locals) body0
            let result ← freshCtx output0.type ctx
            let _ ← emit (.copy result.words output0.words)
            let exit0 ← emit (.jump 0)
            patch branch0 (.branch tests0 (← currentPc))
            let exits ← branchesCtx ctx caller locals value result restArms
            let _ ← emit (.fail "no matching arm")
            let target ← currentPc
            for exit in exit0 :: exits do patch exit (.jump target)
            return result
  termination_by sizeOf expr

  def expressionsCtx [NatCast F] [Zero F] (ctx : Ctx F) (caller : String)
      (locals : Locals) (items : List (Expr F)) : Build F (List Value) := do
    match items with
    | [] => return []
    | item :: items =>
        let value ← expressionCtx ctx caller locals item
        return value :: (← expressionsCtx ctx caller locals items)
  termination_by sizeOf items

  def branchesCtx [NatCast F] [Zero F] (ctx : Ctx F) (caller : String)
      (locals : Locals) (value result : Value) (arms : List (Pattern F × Expr F)) : Build F (List Nat) := do
    match arms with
    | [] => return []
    | (pat, body) :: arms =>
        let (tests, bindings) ← liftM (patternCtx ctx pat value)
        let branch ← emit (.branch tests 0)
        let output ← expressionCtx ctx caller (bindings ++ locals) body
        let _ ← emit (.copy result.words output.words)
        let exit ← emit (.jump 0)
        patch branch (.branch tests (← currentPc))
        return exit :: (← branchesCtx ctx caller locals value result arms)
  termination_by sizeOf arms
end

def functionCtx [NatCast F] [Zero F] (ctx : Ctx F) (fn : Aiur.Function F) :
    Except String (Function F) := do
  let build : Build F Unit := do
    let inputs ← fn.params.mapM fun (name, type) => return (name, ← freshCtx type ctx)
    let result ← expressionCtx ctx fn.name inputs fn.body
    let _ ← emit (.ret result.words)
  let (_, state) ← build.run {}
  return ⟨fn.name, fn.params.map Prod.snd, fn.result, state.registers, state.code⟩

def expression [NatCast F] [Zero F] (program : Aiur.Program F) (caller : String)
    (locals : Locals) (expr : Expr F) : Build F Value :=
  expressionCtx (Ctx.ofProgram program) caller locals expr

def expressions [NatCast F] [Zero F] (program : Aiur.Program F) (caller : String)
    (locals : Locals) (items : List (Expr F)) : Build F (List Value) :=
  expressionsCtx (Ctx.ofProgram program) caller locals items

def branches [NatCast F] [Zero F] (program : Aiur.Program F) (caller : String)
    (locals : Locals) (value result : Value) (arms : List (Pattern F × Expr F)) : Build F (List Nat) :=
  branchesCtx (Ctx.ofProgram program) caller locals value result arms

def function [NatCast F] [Zero F] (program : Aiur.Program F) (fn : Aiur.Function F) :
    Except String (Function F) :=
  functionCtx (Ctx.ofProgram program) fn

end Compiler

/-- Executor compilation reusing an already-proved `typecheck program = .ok ()`,
compiling functions and encoding tables in parallel. -/
def compileChecked [NatCast F] [Zero F] [DecidableEq F] (program : Aiur.Program F)
    (_htc : typecheck program = .ok ()) (entries : List String) : Except String (Bytecode F) := do
  if !program.enums.tagsValid F then throw "enum tags collide in the execution field"
  for entry in entries do let _ ← (checkEntry program entry).mapError reprStr
  let ctx := Compiler.Ctx.ofProgram program
  let fnTasks := program.functions.map fun fn =>
    Task.spawn (prio := .default) fun _ => Compiler.functionCtx ctx fn
  let tblTasks := program.tables.map fun table =>
    Task.spawn (prio := .default) fun _ => do
      let layout ← (program.enums.layout table.rowType).mapError reprStr
      let rows ← table.rows.mapM fun row =>
        Compiler.need (layout.encode row.toValue) s!"cannot encode table {table.name}"
      return ⟨table.name, table.rowType, rows⟩
  let functions ← fnTasks.mapM (·.get)
  let tables ← tblTasks.mapM (·.get)
  let tableNames := program.tables.map (·.name)
  let maps := program.maps.map fun map =>
    ⟨map.name, map.params.map Prod.snd, map.result, tableNames.idxOf map.input, tableNames.idxOf map.output⟩
  let entries ← entries.mapM fun name => return (name, ← ctx.callable name)
  return ⟨functions, program.enums, tables, maps, entries⟩

/-- Executor compilation changes neither the source predicate nor the circuit
compiler. No circuit data or circuit layout is exported here. -/
def compile [NatCast F] [Zero F] [DecidableEq F] (program : Aiur.Program F)
    (entries : List String) : Except String (Bytecode F) := do
  match htc : typecheck program with
  | .error e => throw (reprStr e)
  | .ok () => compileChecked program htc entries

end Aiur.Execution

namespace Aiur.Generic

/-- Compile execution bytecode from a checked source and its entrypoints. -/
@[nospecialize] def Source.compileExecution [NatCast F] [Zero F] [DecidableEq F]
    (source : Source F) (entries : List String) : Except String (Execution.Bytecode F) := do
  let specialized ← Generic.specialize source entries
  let inlined ← Inlining.prepareChecked specialized.program specialized.valid.1 specialized.inlineNames entries
  Execution.compileChecked inlined.program inlined.valid.1 entries

end Aiur.Generic

namespace Aiur.Modules

/-- Compile execution bytecode from an already-specialized and inlined program,
avoiding a duplicate `Generic.specialize` + `Inlining.prepare` + `typecheck` pass
when the caller also builds a trace plan from the same inlined program. -/
def Prepared.compileExecutionFromInlined [NatCast F] [Zero F] [DecidableEq F]
    (prepared : Prepared (program : Program F)) (inlined : Aiur.Program F)
    (htc : typecheck inlined = .ok ()) :
    Except String (Execution.Bytecode F) := do
  let code ← Execution.compileChecked inlined htc prepared.entries
  let ctx := Execution.Compiler.Ctx.ofProgram inlined
  let entries ← prepared.selections.mapM fun entry => do
    return (entry.external, ← ctx.callable entry.resolved.name)
  return { code with entries }

/-- Reuse source preparation, specialization and mandatory inlining. -/
def Prepared.compileExecution [NatCast F] [Zero F] [DecidableEq F]
    (prepared : Prepared (program : Program F)) : Except String (Execution.Bytecode F) := do
  let specialized ← Generic.specialize prepared.environment.source prepared.entries
  let inlined ← Inlining.prepareChecked specialized.program specialized.valid.1 specialized.inlineNames prepared.entries
  prepared.compileExecutionFromInlined inlined.program inlined.valid.1

end Aiur.Modules
