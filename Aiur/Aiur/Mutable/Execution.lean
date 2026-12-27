import Aiur.Mutable.Typecheck
import Std.Data.HashMap

set_option backward.do.legacy false

/-! # Mutable Aiur Bytecode & Compiler (`Aiur.Mutable.Execution`)

Execution bytecode instructions (all 24 opcodes including mutable RAM `alloc`,
`read`, `write`, `mutPtrEq` and mutable slice `allocSlice`, `sliceLen`,
`sliceRead`, `sliceWrite`, `sliceSub`), program-level `noMemoize` and
per-function `isMutable` metadata, total pure bytecode compiler
`compileBytecode`, and structural preservation proofs.
-/

namespace Aiur.Mutable

abbrev MutRegister := Nat

/-- Execution instructions for Mutable Aiur, extending `Aiur.Execution.Instruction`
with mutable RAM (`alloc`, `read`, `write`, `mutPtrEq`) and mutable slice
(`allocSlice`, `sliceLen`, `sliceRead`, `sliceWrite`, `sliceSub`) operations. -/
inductive MutInstruction (F : Type) where
  | literal (dest : MutRegister) (value : F)
  | copy (dest source : List MutRegister)
  | neg (dest source : MutRegister)
  | binary (dest : MutRegister) (op : Aiur.BinOp) (left right : MutRegister)
  | guard (tests : List (MutRegister × F)) (message : String)
  | branch (tests : List (MutRegister × F)) (otherwise : Nat)
  | jump (target : Nat)
  | call (function : Nat) (args dest : List MutRegister)
  | store (type : MutTy) (value : List MutRegister) (dest : MutRegister)
  | load (type : MutTy) (pointer : MutRegister) (dest : List MutRegister)
  | hint (type keyType : MutTy) (key dest : List MutRegister) (channel : String := "")
  | assertEq (left right : List MutRegister) (assertion : Aiur.Assertion)
  | ret (value : List MutRegister)
  | fail (message : String)
  | ptrEq (dest left right : MutRegister)
  | alloc (type : MutTy) (values : List MutRegister) (dest : MutRegister)
  | read (type : MutTy) (pointer : MutRegister) (dest : List MutRegister)
  | write (type : MutTy) (pointer : MutRegister) (values : List MutRegister)
  | mutPtrEq (dest left right : MutRegister)
  | allocSlice (type : MutTy) (init : List MutRegister) (len : MutRegister) (dest : List MutRegister)
  | sliceLen (type : MutTy) (slice : List MutRegister) (dest : MutRegister)
  | sliceRead (type : MutTy) (slice : List MutRegister) (index : MutRegister) (dest : List MutRegister)
  | sliceWrite (type : MutTy) (slice : List MutRegister) (index : MutRegister) (values : List MutRegister)
  | sliceSub (type : MutTy) (slice : List MutRegister) (start len : MutRegister) (dest : List MutRegister)
  deriving Repr, BEq

structure MutBytecodeFunction (F : Type) where
  name : String
  params : List MutTy
  result : MutTy
  registers : Nat
  code : Array (MutInstruction F)
  isMutable : Bool := false
  deriving Repr, BEq

structure MutBytecodeMap where
  name : String
  params : List MutTy
  result : MutTy
  input : Nat
  output : Nat
  deriving Repr, BEq

structure MutBytecodeTable (F : Type) where
  name : String
  type : MutTy
  rows : List (List F)
  deriving Repr, BEq

structure MutBytecode (F : Type) where
  functions : List (MutBytecodeFunction F)
  enums : MutDeclarations
  tables : List (MutBytecodeTable F)
  maps : List MutBytecodeMap
  entries : List (String × Nat)
  noMemoize : Bool := false
  deriving Repr, BEq

/-- True iff `mutSlice` occurs anywhere inside a `MutTy`. -/
def MutTy.hasSlice : MutTy → Bool
  | .field | .enum _ => false
  | .ptr target | .mutPtr target => target.hasSlice
  | .mutSlice _ => true
  | .tuple items => (items.map MutTy.hasSlice).any id
termination_by ty => sizeOf ty

/-- True iff an instruction is a slice opcode or mentions a `mutSlice` type. -/
def MutInstruction.usesSlice : MutInstruction F → Bool
  | .allocSlice _ _ _ _ | .sliceLen _ _ _ | .sliceRead _ _ _ _
  | .sliceWrite _ _ _ _ | .sliceSub _ _ _ _ _ => true
  | .store ty _ _ | .load ty _ _ | .alloc ty _ _ | .read ty _ _ | .write ty _ _ => ty.hasSlice
  | .hint ty keyTy _ _ _ => ty.hasSlice || keyTy.hasSlice
  | _ => false

/-- True iff at least one compiled bytecode function is mutable. -/
def MutBytecode.hasMutableFunctions (bc : MutBytecode F) : Bool :=
  bc.functions.any (·.isMutable)

/-- True iff the bytecode program uses the append-only push log
(global `noMemoize = true` or at least one mutable function). -/
def MutBytecode.hasPushLogFunctions (bc : MutBytecode F) : Bool :=
  bc.noMemoize || bc.hasMutableFunctions

/-- True iff the bytecode program mentions any slice opcode or `mutSlice` type. -/
def MutBytecode.hasSliceOpsOrTypes (bc : MutBytecode F) : Bool :=
  bc.functions.any (fun f =>
    f.params.any MutTy.hasSlice || f.result.hasSlice || f.code.any MutInstruction.usesSlice) ||
  bc.enums.any (fun e => e.constructors.any (fun c => c.fields.any MutTy.hasSlice)) ||
  bc.tables.any (fun t => t.type.hasSlice) ||
  bc.maps.any (fun m => m.params.any MutTy.hasSlice || m.result.hasSlice)

/-- True iff the bytecode program requires version 3 binary/JSON encoding. -/
def MutBytecode.needsV3 (bc : MutBytecode F) : Bool :=
  bc.noMemoize || bc.hasMutableFunctions || bc.hasSliceOpsOrTypes

namespace MutCompiler

abbrev Value := MutWireValue MutRegister
abbrev Locals := List (String × Value)

structure State (F : Type) where
  registers : Nat := 0
  code : Array (MutInstruction F) := #[]

abbrev Build (F : Type) := StateT (State F) (Except String)

def need (value : Option α) (message : String) : Except String α :=
  match value with
  | some x => .ok x
  | none => .error message

def emit (instruction : MutInstruction F) : Build F Nat := fun state =>
  match state with
  | ⟨registers, code⟩ =>
      let pc := code.size
      .ok (pc, ⟨registers, code.push instruction⟩)

def patch (pc : Nat) (instruction : MutInstruction F) : Build F Unit := fun state =>
  match state with
  | ⟨registers, code⟩ =>
      if pc ≥ code.size then .error "invalid bytecode patch"
      else .ok ((), ⟨registers, code.set! pc instruction⟩)

private def currentPc : Build F Nat := fun state =>
  .ok (state.code.size, state)

def scalar (value : Value) : Except String MutRegister :=
  match value.words with
  | [word] => return word
  | _ => throw "expected one execution register"

/-- Canonical callable IDs enumerate functions first, then maps. -/
def callableNames (program : MutProgram F) : List String :=
  program.functions.map (·.name) ++ program.maps.map (·.name)

def callableIndex (program : MutProgram F) (name : String) : Except String Nat :=
  match (callableNames program).findIdx? (· == name) with
  | some idx => .ok idx
  | none => .error s!"unknown callable {name}"

mutual
  private def tyWidthWith (enumWidths : Std.HashMap String Nat) : MutTy → Option Nat
    | .field | .ptr _ | .mutPtr _ => some 1
    | .mutSlice _ => some 2
    | .tuple items => tyListWidthWith enumWidths items 0
    | .enum name => enumWidths[name]?
  termination_by type => sizeOf type

  private def tyListWidthWith (enumWidths : Std.HashMap String Nat) :
      List MutTy → Nat → Option Nat
    | [], acc => some acc
    | t :: ts, acc => do
        let w ← tyWidthWith enumWidths t
        tyListWidthWith enumWidths ts (acc + w)
  termination_by items _ => sizeOf items
end

private def computeEnumWidths (decls : MutDeclarations) : Std.HashMap String Nat :=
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
                let width := MutLayout.tagWidth decl.constructors.length + maxPayload
                (w.insert decl.name width, true)
            | none => (w, ch)
        if changed then pass fuel' next else next
  pass (decls.length + 1) {}

private def signatureMap (program : MutProgram F) : Std.HashMap String MutSignature :=
  let withMaps := program.maps.foldr
    (fun m acc => acc.insert m.name ⟨m.params, m.result, false⟩) {}
  program.functions.foldr
    (fun fn acc => acc.insert fn.name ⟨fn.params, fn.result, fn.isMutable⟩) withMaps

structure Ctx (F : Type) where
  program : MutProgram F
  sigMap : Std.HashMap String MutSignature
  callableMap : Std.HashMap String Nat
  enumMap : Std.HashMap String MutEnumDecl
  enumWidths : Std.HashMap String Nat

def Ctx.ofProgram (program : MutProgram F) : Ctx F :=
  let names := callableNames program
  let callableMap := names.zipIdx.foldr (fun (n, i) acc => acc.insert n i) {}
  let enumMap := program.enums.foldr (fun d acc => acc.insert d.name d) {}
  let enumWidths := computeEnumWidths program.enums
  { program, sigMap := signatureMap program, callableMap, enumMap, enumWidths }

def Ctx.callable (ctx : Ctx F) (name : String) : Except String Nat :=
  match ctx.callableMap[name]? with
  | some idx => .ok idx
  | none => throw s!"unknown callable {name}"

def Ctx.typeWidth (ctx : Ctx F) (type : MutTy) : Except String Nat :=
  match tyWidthWith ctx.enumWidths type with
  | some w => .ok w
  | none => ((ctx.program.enums.layout type).mapError reprStr).map MutLayout.width

def freshCtx (type : MutTy) (ctx : Ctx F) : Build F Value := fun state =>
  match ctx.typeWidth type with
  | .error e => .error e
  | .ok width =>
      match state with
      | ⟨registers, code⟩ =>
          .ok (⟨type, (List.range width).map (registers + ·)⟩, ⟨registers + width, code⟩)

def splitCtx (ctx : Ctx F) : List MutTy → List MutRegister → Except String (List Value)
  | [], [] => return []
  | type :: types, words => do
      let width ← ctx.typeWidth type
      if words.length < width then throw "short execution value"
      return ⟨type, words.take width⟩ :: (← splitCtx ctx types (words.drop width))
  | [], _ :: _ => throw "long execution value"

mutual
  def patternCtx [NatCast F] (ctx : Ctx F) (pat : MutPattern F) (value : Value) :
      Except String (List (MutRegister × F) × Locals) := do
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

  def patternsCtx [NatCast F] (ctx : Ctx F) (pats : List (MutPattern F))
      (values : List Value) : Except String (List (MutRegister × F) × Locals) := do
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
      (locals : Locals) (expr : MutExpr F) : Build F Value := do
    match expr with
    | .var name =>
        let some (_, value) := locals.find? (·.1 == name) | throw s!"unbound register {name}"
        return value
    | .literal constant =>
        let value ← freshCtx .field ctx
        let _ ← emit (.literal (← liftM (scalar value)) constant)
        return value
    | .tuple items => return MutWireValue.tuple (← expressionsCtx ctx caller locals items)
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
    | .assertEq assertion left right =>
        let left ← expressionCtx ctx caller locals left
        let right ← expressionCtx ctx caller locals right
        let _ ← emit (.assertEq left.words right.words assertion)
        return ⟨.tuple [], []⟩
    | .ptrEq left right =>
        let left ← expressionCtx ctx caller locals left
        let right ← expressionCtx ctx caller locals right
        let result ← freshCtx .field ctx
        let _ ← emit (.ptrEq (← liftM (scalar result)) (← liftM (scalar left)) (← liftM (scalar right)))
        return result
    | .mutPtrEq left right =>
        let left ← expressionCtx ctx caller locals left
        let right ← expressionCtx ctx caller locals right
        let result ← freshCtx .field ctx
        let _ ← emit (.mutPtrEq (← liftM (scalar result)) (← liftM (scalar left)) (← liftM (scalar right)))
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
    | .alloc expr =>
        let value ← expressionCtx ctx caller locals expr
        let result ← freshCtx (.mutPtr value.type) ctx
        let _ ← emit (.alloc value.type value.words (← liftM (scalar result)))
        return result
    | .read expr =>
        let pointer ← expressionCtx ctx caller locals expr
        let .mutPtr target := pointer.type | throw "read on non-mutable-pointer"
        let result ← freshCtx target ctx
        let _ ← emit (.read target (← liftM (scalar pointer)) result.words)
        return result
    | .write pointer value =>
        let ptrVal ← expressionCtx ctx caller locals pointer
        let .mutPtr target := ptrVal.type | throw "write on non-mutable-pointer"
        let val ← expressionCtx ctx caller locals value
        if val.type != target then throw "write value type mismatch"
        let _ ← emit (.write target (← liftM (scalar ptrVal)) val.words)
        return ⟨.tuple [], []⟩
    | .allocSlice init len =>
        let initVal ← expressionCtx ctx caller locals init
        let lenVal ← expressionCtx ctx caller locals len
        let result ← freshCtx (.mutSlice initVal.type) ctx
        let _ ← emit (.allocSlice initVal.type initVal.words (← liftM (scalar lenVal)) result.words)
        return result
    | .sliceLen slice =>
        let sliceVal ← expressionCtx ctx caller locals slice
        let .mutSlice target := sliceVal.type | throw "slice_len on non-mutable-slice"
        let result ← freshCtx .field ctx
        let _ ← emit (.sliceLen target sliceVal.words (← liftM (scalar result)))
        return result
    | .sliceRead slice index =>
        let sliceVal ← expressionCtx ctx caller locals slice
        let .mutSlice target := sliceVal.type | throw "slice_read on non-mutable-slice"
        let idxVal ← expressionCtx ctx caller locals index
        let result ← freshCtx target ctx
        let _ ← emit (.sliceRead target sliceVal.words (← liftM (scalar idxVal)) result.words)
        return result
    | .sliceWrite slice index value =>
        let sliceVal ← expressionCtx ctx caller locals slice
        let .mutSlice target := sliceVal.type | throw "slice_write on non-mutable-slice"
        let idxVal ← expressionCtx ctx caller locals index
        let val ← expressionCtx ctx caller locals value
        if val.type != target then throw "slice_write value type mismatch"
        let _ ← emit (.sliceWrite target sliceVal.words (← liftM (scalar idxVal)) val.words)
        return ⟨.tuple [], []⟩
    | .sliceSub slice start len =>
        let sliceVal ← expressionCtx ctx caller locals slice
        let .mutSlice target := sliceVal.type | throw "slice_sub on non-mutable-slice"
        let startVal ← expressionCtx ctx caller locals start
        let lenVal ← expressionCtx ctx caller locals len
        let result ← freshCtx (.mutSlice target) ctx
        let _ ← emit (.sliceSub target sliceVal.words (← liftM (scalar startVal))
          (← liftM (scalar lenVal)) result.words)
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
      (locals : Locals) (items : List (MutExpr F)) : Build F (List Value) := do
    match items with
    | [] => return []
    | item :: items =>
        let value ← expressionCtx ctx caller locals item
        return value :: (← expressionsCtx ctx caller locals items)
  termination_by sizeOf items

  def branchesCtx [NatCast F] [Zero F] (ctx : Ctx F) (caller : String)
      (locals : Locals) (value result : Value) (arms : List (MutPattern F × MutExpr F)) :
      Build F (List Nat) := do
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

def functionCtx [NatCast F] [Zero F] (ctx : Ctx F) (fn : MutFunction F) :
    Except String (MutBytecodeFunction F) := do
  let build : Build F Unit := do
    let inputs ← fn.params.mapM fun (name, type) => return (name, ← freshCtx type ctx)
    let result ← expressionCtx ctx fn.name inputs fn.body
    let _ ← emit (.ret result.words)
  let (_, state) ← build.run {}
  return ⟨fn.name, fn.params.map Prod.snd, fn.result, state.registers, state.code, fn.isMutable⟩

end MutCompiler

/-- Compile Mutable Aiur bytecode reusing an already-checked `typecheck program = .ok ()`. -/
def compileBytecodeChecked [NatCast F] [Zero F] [DecidableEq F] (program : MutProgram F)
    (_htc : typecheck program = .ok ()) (entries : List String) : Except String (MutBytecode F) := do
  if !program.enums.tagsValid F then throw "enum tags collide in the execution field"
  for entry in entries do let _ ← (checkEntry program entry).mapError reprStr
  let ctx := MutCompiler.Ctx.ofProgram program
  let functions ← program.functions.mapM (MutCompiler.functionCtx ctx)
  let tables ← program.tables.mapM fun table => do
    let layout ← (program.enums.layout table.rowType).mapError reprStr
    let rows ← table.rows.mapM fun row =>
      MutCompiler.need (layout.encode row.toValue) s!"cannot encode table {table.name}"
    return ⟨table.name, table.rowType, rows⟩
  let tableNames := program.tables.map (·.name)
  let maps := program.maps.map fun map =>
    ⟨map.name, map.params.map Prod.snd, map.result, tableNames.idxOf map.input, tableNames.idxOf map.output⟩
  let resolvedEntries ← entries.mapM fun name =>
    return (name, ← MutCompiler.callableIndex program name)
  return ⟨functions, program.enums, tables, maps, resolvedEntries, program.noMemoize⟩

/-- Typecheck and compile a Mutable Aiur program into execution bytecode over `[Field F]`. -/
def compileBytecode [Field F] [DecidableEq F] (program : MutProgram F)
    (entries : List String) : Except String (MutBytecode F) := do
  match htc : typecheck program with
  | .error e => throw (reprStr e)
  | .ok () => compileBytecodeChecked program htc entries

/-! ### Structural Preservation Proofs -/

private theorem functionCtx_meta [NatCast F] [Zero F]
    {ctx : MutCompiler.Ctx F} {fn : MutFunction F} {compiled : MutBytecodeFunction F}
    (h : MutCompiler.functionCtx ctx fn = .ok compiled) :
    compiled.name = fn.name ∧ compiled.isMutable = fn.isMutable := by
  unfold MutCompiler.functionCtx at h
  obtain ⟨⟨_, _⟩, _, finished⟩ := Aiur.except_bind_ok.mp h
  have eq := Aiur.except_pure_ok.mp finished
  subst eq
  exact ⟨rfl, rfl⟩

private theorem mapM_functionCtx_meta [NatCast F] [Zero F]
    (ctx : MutCompiler.Ctx F) (fns : List (MutFunction F))
    {compiled : List (MutBytecodeFunction F)}
    (h : fns.mapM (MutCompiler.functionCtx ctx) = .ok compiled) :
    compiled.map (fun f => (f.name, f.isMutable)) =
      fns.map (fun f => (f.name, f.isMutable)) := by
  induction fns generalizing compiled with
  | nil =>
      simp only [List.mapM_nil, Aiur.except_pure_ok] at h
      subst h
      rfl
  | cons fn rest ih =>
      simp only [List.mapM_cons] at h
      obtain ⟨c, hc, hrest⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨cs, hcs, finished⟩ := Aiur.except_bind_ok.mp hrest
      have eq := Aiur.except_pure_ok.mp finished
      subst eq
      have hmeta := functionCtx_meta hc
      simp [hmeta.1, hmeta.2, ih hcs]

private theorem findIdx?_beq_spec {xs : List String} {name : String} {idx : Nat}
    (h : xs.findIdx? (· == name) = some idx) :
    idx < xs.length ∧ xs[idx]? = some name := by
  induction xs generalizing idx with
  | nil => simp [List.findIdx?, List.findIdx?.go] at h
  | cons x xs ih =>
      rw [List.findIdx?_cons] at h
      cases hEq : (x == name) with
      | true =>
          simp only [hEq, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨Nat.zero_lt_succ _, by simpa [beq_iff_eq] using hEq⟩
      | false =>
          simp only [hEq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨j, hj, rfl⟩ := h
          obtain ⟨hbound, hget⟩ := ih hj
          exact ⟨Nat.succ_lt_succ hbound, by simpa using hget⟩

private theorem callableIndex_spec {program : MutProgram F} {name : String} {idx : Nat}
    (h : MutCompiler.callableIndex program name = .ok idx) :
    idx < (MutCompiler.callableNames program).length ∧
      (MutCompiler.callableNames program)[idx]? = some name := by
  unfold MutCompiler.callableIndex at h
  cases hfind : (MutCompiler.callableNames program).findIdx? (· == name) with
  | none => simp [hfind] at h
  | some j =>
      simp only [hfind, Except.ok.injEq] at h
      subst h
      exact findIdx?_beq_spec hfind

private theorem mapM_entries_spec (program : MutProgram F) (entries : List String)
    {resolved : List (String × Nat)}
    (h : entries.mapM (fun name => do return (name, ← MutCompiler.callableIndex program name)) = .ok resolved) :
    resolved.map Prod.fst = entries ∧
      ∀ entry ∈ resolved,
        entry.2 < (MutCompiler.callableNames program).length ∧
          (MutCompiler.callableNames program)[entry.2]? = some entry.1 := by
  induction entries generalizing resolved with
  | nil =>
      simp only [List.mapM_nil, Aiur.except_pure_ok] at h
      subst h
      simp
  | cons name rest ih =>
      simp only [List.mapM_cons] at h
      obtain ⟨pair, hpair, hrest⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨idx, hidx, hpairEq⟩ := Aiur.except_bind_ok.mp hpair
      have hpairDef := Aiur.except_pure_ok.mp hpairEq
      subst hpairDef
      obtain ⟨tail, htail, finished⟩ := Aiur.except_bind_ok.mp hrest
      have hresEq := Aiur.except_pure_ok.mp finished
      subst hresEq
      obtain ⟨hfst, hmem⟩ := ih htail
      refine ⟨by simp [hfst], fun entry he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact callableIndex_spec hidx
      · exact hmem entry he

/-- Compiled bytecode preserves global `noMemoize`, exact function names and `isMutable` flags
in order, and every resolved entrypoint refers to a valid callable index whose name matches. -/
theorem compileBytecode_preserves_flags [Field F] [DecidableEq F]
    {program : MutProgram F} {entries : List String} {bc : MutBytecode F}
    (h : compileBytecode program entries = .ok bc) :
    bc.noMemoize = program.noMemoize ∧
    bc.functions.map (fun f => (f.name, f.isMutable)) =
      program.functions.map (fun f => (f.name, f.isMutable)) ∧
    bc.entries.map Prod.fst = entries ∧
    ∀ entry ∈ bc.entries,
      entry.2 < bc.functions.length + bc.maps.length ∧
      (bc.functions.map (·.name) ++ bc.maps.map (·.name))[entry.2]? = some entry.1 := by
  unfold compileBytecode at h
  split at h
  · simp at h
  · unfold compileBytecodeChecked at h
    split at h
    · simp [bind, Except.bind] at h
    · obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨functions, hfns, h⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨tables, _, h⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨resolvedEntries, hentries, finished⟩ := Aiur.except_bind_ok.mp h
      have hbc := Aiur.except_pure_ok.mp finished
      subst hbc
      have hmeta := mapM_functionCtx_meta (MutCompiler.Ctx.ofProgram program) program.functions hfns
      have hfnNames : functions.map (·.name) = program.functions.map (·.name) := by
        have := congrArg (List.map Prod.fst) hmeta
        simpa [List.map_map, Function.comp_def] using this
      have hfnLen : functions.length = program.functions.length := by
        have := congrArg List.length hfnNames
        simpa using this
      obtain ⟨hentriesFst, hentriesSpec⟩ := mapM_entries_spec program entries hentries
      refine ⟨rfl, hmeta, hentriesFst, fun entry he => ?_⟩
      obtain ⟨hbound, hget⟩ := hentriesSpec entry he
      have hmapNames :
          (program.maps.map fun map =>
            ({ name := map.name, params := map.params.map Prod.snd, result := map.result,
               input := (program.tables.map (·.name)).idxOf map.input,
               output := (program.tables.map (·.name)).idxOf map.output : MutBytecodeMap })).map (·.name) =
          program.maps.map (·.name) := by
        simp [List.map_map, Function.comp_def]
      simp only [MutCompiler.callableNames, List.length_append, List.length_map] at hbound
      simp only [MutCompiler.callableNames] at hget
      refine ⟨by simpa [hfnLen] using hbound, ?_⟩
      simpa [hfnNames, hmapNames] using hget

/-- Compiled bytecode preserves exact function names and `isMutable` flags in order,
and every resolved entrypoint refers to a valid callable index whose name matches. -/
theorem compileBytecode_preserves_isMutable [Field F] [DecidableEq F]
    {program : MutProgram F} {entries : List String} {bc : MutBytecode F}
    (h : compileBytecode program entries = .ok bc) :
    bc.functions.map (fun f => (f.name, f.isMutable)) =
      program.functions.map (fun f => (f.name, f.isMutable)) ∧
    bc.entries.map Prod.fst = entries ∧
    ∀ entry ∈ bc.entries,
      entry.2 < bc.functions.length + bc.maps.length ∧
      (bc.functions.map (·.name) ++ bc.maps.map (·.name))[entry.2]? = some entry.1 :=
  (compileBytecode_preserves_flags h).2

/-- Compiled bytecode preserves global `noMemoize`. -/
theorem compileBytecode_preserves_noMemoize [Field F] [DecidableEq F]
    {program : MutProgram F} {entries : List String} {bc : MutBytecode F}
    (h : compileBytecode program entries = .ok bc) :
    bc.noMemoize = program.noMemoize :=
  (compileBytecode_preserves_flags h).1

/-- Bytecode mutability summary matches whether any source function is mutable. -/
theorem compileBytecode_hasMutableFunctions [Field F] [DecidableEq F]
    {program : MutProgram F} {entries : List String} {bc : MutBytecode F}
    (h : compileBytecode program entries = .ok bc) :
    bc.hasMutableFunctions = program.functions.any (·.isMutable) := by
  have hmeta := (compileBytecode_preserves_isMutable h).1
  have hflags : bc.functions.map (·.isMutable) = program.functions.map (·.isMutable) := by
    have := congrArg (List.map Prod.snd) hmeta
    simpa [List.map_map, Function.comp_def] using this
  have h1 : (bc.functions.map (·.isMutable)).any id = bc.functions.any (·.isMutable) := by
    rw [List.any_map]; rfl
  have h2 : (program.functions.map (·.isMutable)).any id = program.functions.any (·.isMutable) := by
    rw [List.any_map]; rfl
  rw [MutBytecode.hasMutableFunctions, ← h1, ← h2, hflags]

/-- Bytecode push-log summary matches whether the program sets global `noMemoize`
or contains any mutable function. -/
theorem compileBytecode_hasPushLogFunctions [Field F] [DecidableEq F]
    {program : MutProgram F} {entries : List String} {bc : MutBytecode F}
    (h : compileBytecode program entries = .ok bc) :
    bc.hasPushLogFunctions = (program.noMemoize || program.functions.any (·.isMutable)) := by
  rw [MutBytecode.hasPushLogFunctions, compileBytecode_preserves_noMemoize h,
    compileBytecode_hasMutableFunctions h]

end Aiur.Mutable
