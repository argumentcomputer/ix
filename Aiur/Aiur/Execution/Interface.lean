import Aiur.Execution.Compile
import Aiur.Execution.Data

namespace Aiur.Execution

/-- Source-facing descriptions survive only at the public boundary. There is
deliberately no pointer or opaque variant, even for zero-width arrays. -/
inductive IOType where
  | field
  | tuple (items : List IOType)
  | array (element : IOType) (length : Nat)
  | record (name : String) (fields : List (String × IOType))
  | enum (name : String) (constructors : List (String × List IOType))
  deriving Repr

mutual
  def IOType.beq : IOType → IOType → Bool
    | .field, .field => true
    | .tuple xs, .tuple ys => IOType.listBeq xs ys
    | .array e n, .array e' n' => IOType.beq e e' && n == n'
    | .record n fs, .record n' fs' => n == n' && IOType.fieldsBeq fs fs'
    | .enum n cs, .enum n' cs' => n == n' && IOType.ctorsBeq cs cs'
    | _, _ => false
  termination_by left _ => sizeOf left

  def IOType.listBeq : List IOType → List IOType → Bool
    | [], [] => true
    | x :: xs, y :: ys => IOType.beq x y && IOType.listBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left

  def IOType.fieldsBeq : List (String × IOType) → List (String × IOType) → Bool
    | [], [] => true
    | (n, t) :: xs, (n', t') :: ys => n == n' && IOType.beq t t' && IOType.fieldsBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left

  def IOType.ctorsBeq : List (String × List IOType) → List (String × List IOType) → Bool
    | [], [] => true
    | (n, ts) :: xs, (n', ts') :: ys => n == n' && IOType.listBeq ts ts' && IOType.ctorsBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left
end

instance : BEq IOType := ⟨IOType.beq⟩

structure Interface where
  name : String
  inputs : List IOType
  output : Option IOType
  deriving Repr, BEq

def typeName : Generic.Ty → String
  | .field => "Field"
  | .param name => name
  | .ptr type => "&" ++ typeName type
  | .array type length => "[" ++ typeName type ++ "; " ++ toString length ++ "]"
  | .tuple items => "(" ++ String.intercalate ", " (items.map typeName) ++
      (if items.length == 1 then ",)" else ")")
  | .named name args => name ++ if args.isEmpty then "" else
      "<" ++ String.intercalate ", " (args.map typeName) ++ ">"
termination_by type => sizeOf type

/-- Inspect retained declarations before representation aliases disappear. -/
def IOType.ofSource (p : Generic.Program α) (opaqueNames : List String) :
    Nat → Generic.Ty → Option IOType
  | 0, _ => none
  | fuel + 1, type => do
      match type with
      | .field => return .field
      | .ptr _ | .param _ => none
      | .tuple items => return .tuple (← items.mapM (IOType.ofSource p opaqueNames fuel))
      | .array element length => return .array (← IOType.ofSource p opaqueNames fuel element) length
      | .named name args =>
          if opaqueNames.contains name then none else do
            if let some decl := p.aliases.find? (·.name == name) then
              if decl.typeParams.length != args.length then none else
                IOType.ofSource p opaqueNames fuel (decl.target.subst (decl.typeParams.zip args))
            else if let some decl := p.findStruct? name then
              if decl.typeParams.length != args.length then none else do
                let fields ← decl.fields.mapM fun (fieldName, type) => do
                  return (fieldName, ← IOType.ofSource p opaqueNames fuel (type.subst (decl.typeParams.zip args)))
                return .record (typeName type) fields
            else do
              let decl ← p.findEnum? name
              if decl.typeParams.length != args.length then none else do
                let ctors ← decl.constructors.mapM fun ctor => do
                  let fields ← ctor.fields.mapM fun type =>
                    IOType.ofSource p opaqueNames fuel (type.subst (decl.typeParams.zip args))
                  return (ctor.name, fields)
                return .enum (typeName type) ctors

structure Export (F : Type) where
  bytecode : Bytecode F
  interfaces : List Interface
  dataTypes : DataTypes := {}
  deriving Repr, BEq

end Aiur.Execution

namespace Aiur.Generic

def Source.exportExecution [NatCast F] [Zero F] [DecidableEq F]
    (source : Source F) (entries : List String) (opaqueNames : List String := []) :
    Except String (Execution.Export F) := do
  let code ← source.compileExecution entries
  let program := source.program
  let interfaces ← entries.mapM fun name => do
    let some fn := program.findFunction? name
      | throw s!"missing source entry {name}"
    let inputs ← fn.params.mapM fun (_, type) =>
      Execution.Compiler.need (Execution.IOType.ofSource program opaqueNames 1024 type)
        s!"entry {name} has no public IO representation"
    let output := Execution.IOType.ofSource program opaqueNames 1024 fn.result
    return { name, inputs, output : Execution.Interface }
  return ⟨code, interfaces, Execution.DataTypes.ofSource program opaqueNames⟩

end Aiur.Generic

namespace Aiur.Modules

/-- Export execution bytecode and public IO interfaces from an already-inlined
program, avoiding a duplicate `Generic.specialize` + `Inlining.prepare` + `typecheck` pass. -/
@[nospecialize] def Prepared.exportExecutionFromInlined [NatCast F] [Zero F] [DecidableEq F]
    (prepared : Prepared (program : Program F)) (inlined : Aiur.Program F)
    (htc : typecheck inlined = .ok ()) :
    Except String (Execution.Export F) := do
  let code ← prepared.compileExecutionFromInlined inlined htc
  let (world, _) ← collect program (prepared.selections.map (·.external))
  let opaqueNames := opaqueNames program world (.mk "" [])
  let source := prepared.environment.assembly.program
  let interfaces ← prepared.selections.mapM fun entry => do
    let some fn := source.findFunction? entry.resolved.name
      | throw s!"missing source entry {entry.external}"
    let inputs ← fn.params.mapM fun (_, type) =>
      Execution.Compiler.need (Execution.IOType.ofSource source opaqueNames 1024 type)
        s!"entry {entry.external} has no public IO representation"
    let output := Execution.IOType.ofSource source opaqueNames 1024 fn.result
    return { name := entry.external, inputs, output : Execution.Interface }
  return ⟨code, interfaces, Execution.DataTypes.ofSource source opaqueNames⟩

@[nospecialize] def Prepared.exportExecution [NatCast F] [Zero F] [DecidableEq F]
    (prepared : Prepared (program : Program F)) : Except String (Execution.Export F) := do
  let code ← prepared.compileExecution
  let (world, _) ← collect program (prepared.selections.map (·.external))
  let opaqueNames := opaqueNames program world (.mk "" [])
  let source := prepared.environment.assembly.program
  let interfaces ← prepared.selections.mapM fun entry => do
    let some fn := source.findFunction? entry.resolved.name
      | throw s!"missing source entry {entry.external}"
    let inputs ← fn.params.mapM fun (_, type) =>
      Execution.Compiler.need (Execution.IOType.ofSource source opaqueNames 1024 type)
        s!"entry {entry.external} has no public IO representation"
    let output := Execution.IOType.ofSource source opaqueNames 1024 fn.result
    return { name := entry.external, inputs, output : Execution.Interface }
  return ⟨code, interfaces, Execution.DataTypes.ofSource source opaqueNames⟩

end Aiur.Modules
