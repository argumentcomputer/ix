import Aiur.Mutable.AST

set_option backward.do.legacy false

/-! # Mutable Aiur Type & Effect Checker (`Aiur.Mutable.Typecheck`)

Typechecking and effect checking for Mutable Aiur programs:
- Pure functions (`isMutable = false`) cannot perform `alloc`, `read`, `write`,
  `allocSlice`, `sliceRead`, `sliceWrite`, or call mutable functions.
- Mutable functions (`isMutable = true`) may perform RAM operations and call both pure and mutable functions.
- `mutPtrEq`, `sliceLen`, and `sliceSub` are permitted in both pure and mutable functions
  (opaque address comparison / pure slice metadata & subslice slicing).
- `hint`, `assertEq`, tables, maps, and public entry parameters all require `pointerFree` types
  (rejecting `ptr`, `mutPtr`, and `mutSlice`).
-/

namespace Aiur.Mutable

inductive MutCheckError where
  | invalidDeclarations (error : Aiur.DeclError)
  | pointerType (context : String) (type : MutTy)
  | unknownConstructor (enumName constructor : String)
  | constructorArity (enumName constructor : String) (expected actual : Nat)
  | duplicateFunction (name : String)
  | duplicateParameter (function name : String)
  | duplicateBinding (function name : String)
  | unboundVariable (function name : String)
  | unknownFunction (caller callee : String)
  | arityMismatch (caller callee : String) (expected actual : Nat)
  | typeMismatch (function : String) (expected actual : MutTy)
  | expectedPointer (function : String)
  | expectedMutPointer (function : String)
  | expectedMutSlice (function : String)
  | expectedTuple (function : String)
  | tupleArity (function : String) (expected actual : Nat)
  | projectionBounds (function : String) (index size : Nat)
  | emptyMatch (function : String)
  | mutableOpInPure (function : String)
  | mutableCallInPure (caller callee : String)
  | duplicateTable (name : String)
  | unknownTable (map table : String)
  | malformedTableRow (table : String) (index : Nat)
  | tableRowType (table : String) (index : Nat) (expected actual : MutTy)
  | tableLength (map : String) (inputs outputs : Nat)
  | duplicateInput (map table : String)
  deriving Repr, BEq, DecidableEq

instance : ToString MutCheckError where
  toString
    | .invalidDeclarations error => toString error
    | .pointerType context type => s!"{context} requires a pointer-free type; got {repr type}"
    | .unknownConstructor name ctor => s!"unknown constructor '{name}::{ctor}'"
    | .constructorArity name ctor expected actual =>
        s!"constructor '{name}::{ctor}' has {actual} arguments; expected {expected}"
    | .duplicateFunction name => s!"duplicate function '{name}'"
    | .duplicateParameter fn name => s!"duplicate parameter '{name}' in function '{fn}'"
    | .duplicateBinding fn name => s!"duplicate pattern binding '{name}' in function '{fn}'"
    | .unboundVariable fn name => s!"unbound variable '{name}' in function '{fn}'"
    | .unknownFunction caller callee => s!"unknown function '{callee}' in function '{caller}'"
    | .arityMismatch caller callee expected actual =>
        s!"function '{caller}' calls '{callee}' with {actual} arguments; expected {expected}"
    | .typeMismatch fn expected actual =>
        s!"type mismatch in function '{fn}': expected {repr expected}, got {repr actual}"
    | .expectedPointer fn => s!"expected an immutable pointer in function '{fn}'"
    | .expectedMutPointer fn => s!"expected a mutable pointer in function '{fn}'"
    | .expectedMutSlice fn => s!"expected a mutable slice in function '{fn}'"
    | .expectedTuple fn => s!"expected a tuple in function '{fn}'"
    | .tupleArity fn expected actual =>
        s!"tuple pattern in function '{fn}' has {actual} components; expected {expected}"
    | .projectionBounds fn index size =>
        s!"tuple projection .{index} is out of bounds for size {size} in function '{fn}'"
    | .emptyMatch fn => s!"empty match in function '{fn}'"
    | .mutableOpInPure fn => s!"mutable RAM operation not allowed in pure function '{fn}'"
    | .mutableCallInPure caller callee =>
        s!"pure function '{caller}' cannot call mutable function '{callee}'"
    | .duplicateTable name => s!"duplicate table '{name}'"
    | .unknownTable map table => s!"map '{map}' refers to unknown table '{table}'"
    | .malformedTableRow table index => s!"malformed value in table '{table}', row {index}"
    | .tableRowType table index expected actual =>
        s!"table '{table}', row {index}: expected {repr expected}, got {repr actual}"
    | .tableLength map inputs outputs =>
        s!"map '{map}' has {inputs} input rows and {outputs} output rows"
    | .duplicateInput map table => s!"map '{map}' uses repeated input rows in table '{table}'"

def findDuplicate : List String → List String → Option String
  | [], _ => none
  | name :: rest, seen =>
      if name ∈ seen then some name else findDuplicate rest (name :: seen)

def requireType (caller : String) (expected actual : MutTy) : Except MutCheckError Unit :=
  if expected = actual then .ok () else .error (.typeMismatch caller expected actual)

def requirePointerFree (decls : MutDeclarations) (context : String) (type : MutTy) :
    Except MutCheckError Unit :=
  if type.pointerFree decls then .ok () else .error (.pointerType context type)

def checkHintType (decls : MutDeclarations) (caller : String) (type : MutTy) :
    Except MutCheckError MutTy := do
  (type.checkNames decls).mapError MutCheckError.invalidDeclarations
  requirePointerFree decls s!"hint in '{caller}'" type
  return type

mutual
  def patternTypes (decls : MutDeclarations) (caller : String) (pattern : MutPattern α)
      (type : MutTy) : Except MutCheckError (List (String × MutTy)) := do
    match pattern with
    | .wildcard => return []
    | .bind name => return [(name, type)]
    | .literal _ => requireType caller .field type; return []
    | .tuple patterns =>
        let .tuple types := type | throw (.expectedTuple caller)
        if patterns.length != types.length then
          throw (.tupleArity caller types.length patterns.length)
        patternTypesList decls caller patterns types
    | .construct name ctor patterns =>
        requireType caller (.enum name) type
        let some definition := decls.findConstructor? name ctor
          | throw (.unknownConstructor name ctor)
        if patterns.length != definition.fields.length then
          throw (.constructorArity name ctor definition.fields.length patterns.length)
        patternTypesList decls caller patterns definition.fields
  termination_by sizeOf pattern

  def patternTypesList (decls : MutDeclarations) (caller : String)
      (patterns : List (MutPattern α)) (types : List MutTy) :
      Except MutCheckError (List (String × MutTy)) := do
    match patterns, types with
    | [], [] => return []
    | pattern :: patterns, type :: types =>
        return (← patternTypes decls caller pattern type) ++
          (← patternTypesList decls caller patterns types)
    | _, _ => throw (.tupleArity caller types.length patterns.length)
  termination_by sizeOf patterns
end

def checkPattern (decls : MutDeclarations) (caller : String) (pattern : MutPattern α)
    (type : MutTy) : Except MutCheckError (List (String × MutTy)) := do
  let bindings ← patternTypes decls caller pattern type
  if let some name := findDuplicate (bindings.map Prod.fst) [] then
    throw (.duplicateBinding caller name)
  return bindings

mutual
  /-- Typecheck and effect-check an expression. When `allowMut = false`, RAM operations
  (`alloc`, `read`, `write`, `allocSlice`, `sliceRead`, `sliceWrite`) and calls to
  mutable functions are rejected. -/
  def inferType (program : MutProgram α) (caller : String) (allowMut : Bool)
      (locals : List (String × MutTy)) (expr : MutExpr α) : Except MutCheckError MutTy := do
    match expr with
    | .literal _ => return .field
    | .var name =>
        let some (_, type) := locals.find? (·.1 == name) | throw (.unboundVariable caller name)
        return type
    | .tuple items => return .tuple (← inferTypes program caller allowMut locals items)
    | .construct name ctor args =>
        let some definition := program.enums.findConstructor? name ctor
          | throw (.unknownConstructor name ctor)
        if args.length != definition.fields.length then
          throw (.constructorArity name ctor definition.fields.length args.length)
        let types ← inferTypes program caller allowMut locals args
        for (expected, actual) in definition.fields.zip types do
          requireType caller expected actual
        return .enum name
    | .project value index =>
        let .tuple types ← inferType program caller allowMut locals value
          | throw (.expectedTuple caller)
        let some type := types[index]? | throw (.projectionBounds caller index types.length)
        return type
    | .letValue pattern value body =>
        let type ← inferType program caller allowMut locals value
        let bindings ← checkPattern program.enums caller pattern type
        inferType program caller allowMut (bindings ++ locals) body
    | .store value => return .ptr (← inferType program caller allowMut locals value)
    | .load pointer =>
        let .ptr target ← inferType program caller allowMut locals pointer
          | throw (.expectedPointer caller)
        return target
    | .alloc value =>
        if !allowMut then throw (.mutableOpInPure caller)
        return .mutPtr (← inferType program caller allowMut locals value)
    | .read pointer =>
        if !allowMut then throw (.mutableOpInPure caller)
        let .mutPtr target ← inferType program caller allowMut locals pointer
          | throw (.expectedMutPointer caller)
        return target
    | .write pointer value =>
        if !allowMut then throw (.mutableOpInPure caller)
        let .mutPtr target ← inferType program caller allowMut locals pointer
          | throw (.expectedMutPointer caller)
        requireType caller target (← inferType program caller allowMut locals value)
        return .tuple []
    | .allocSlice init len =>
        if !allowMut then throw (.mutableOpInPure caller)
        let target ← inferType program caller allowMut locals init
        requireType caller .field (← inferType program caller allowMut locals len)
        return .mutSlice target
    | .sliceLen slice =>
        let .mutSlice _ ← inferType program caller allowMut locals slice
          | throw (.expectedMutSlice caller)
        return .field
    | .sliceRead slice index =>
        if !allowMut then throw (.mutableOpInPure caller)
        let .mutSlice target ← inferType program caller allowMut locals slice
          | throw (.expectedMutSlice caller)
        requireType caller .field (← inferType program caller allowMut locals index)
        return target
    | .sliceWrite slice index value =>
        if !allowMut then throw (.mutableOpInPure caller)
        let .mutSlice target ← inferType program caller allowMut locals slice
          | throw (.expectedMutSlice caller)
        requireType caller .field (← inferType program caller allowMut locals index)
        requireType caller target (← inferType program caller allowMut locals value)
        return .tuple []
    | .sliceSub slice start len =>
        let .mutSlice target ← inferType program caller allowMut locals slice
          | throw (.expectedMutSlice caller)
        requireType caller .field (← inferType program caller allowMut locals start)
        requireType caller .field (← inferType program caller allowMut locals len)
        return .mutSlice target
    | .hint type key _ =>
        let keyType ← inferType program caller allowMut locals key
        requirePointerFree program.enums s!"hint key in '{caller}'" keyType
        checkHintType program.enums caller type
    | .neg value =>
        requireType caller .field (← inferType program caller allowMut locals value)
        return .field
    | .binary _ left right =>
        requireType caller .field (← inferType program caller allowMut locals left)
        requireType caller .field (← inferType program caller allowMut locals right)
        return .field
    | .assertEq _ left right =>
        let type ← inferType program caller allowMut locals left
        requireType caller type (← inferType program caller allowMut locals right)
        requirePointerFree program.enums "assert_eq!" type
        return .tuple []
    | .ptrEq left right =>
        let .ptr target ← inferType program caller allowMut locals left
          | throw (.expectedPointer caller)
        requireType caller (.ptr target) (← inferType program caller allowMut locals right)
        return .field
    | .mutPtrEq left right =>
        let .mutPtr target ← inferType program caller allowMut locals left
          | throw (.expectedMutPointer caller)
        requireType caller (.mutPtr target) (← inferType program caller allowMut locals right)
        return .field
    | .call name args =>
        let some fn := program.findSignature? name | throw (.unknownFunction caller name)
        if fn.isMutable && !allowMut then throw (.mutableCallInPure caller name)
        if fn.params.length != args.length then
          throw (.arityMismatch caller name fn.params.length args.length)
        let types ← inferTypes program caller allowMut locals args
        for (expected, actual) in (fn.params.map Prod.snd).zip types do
          requireType caller expected actual
        return fn.result
    | .matchValue scrutinee arms =>
        let type ← inferType program caller allowMut locals scrutinee
        match arms with
        | [] => throw (.emptyMatch caller)
        | (pattern, body) :: rest =>
            let bindings ← checkPattern program.enums caller pattern type
            let result ← inferType program caller allowMut (bindings ++ locals) body
            checkArms program caller allowMut locals type result rest
            return result
  termination_by sizeOf expr

  def inferTypes (program : MutProgram α) (caller : String) (allowMut : Bool)
      (locals : List (String × MutTy)) (exprs : List (MutExpr α)) :
      Except MutCheckError (List MutTy) := do
    match exprs with
    | [] => return []
    | expr :: rest =>
        return (← inferType program caller allowMut locals expr) ::
          (← inferTypes program caller allowMut locals rest)
  termination_by sizeOf exprs

  def checkArms (program : MutProgram α) (caller : String) (allowMut : Bool)
      (locals : List (String × MutTy)) (scrutinee result : MutTy)
      (arms : List (MutPattern α × MutExpr α)) : Except MutCheckError Unit := do
    match arms with
    | [] => return ()
    | (pattern, body) :: rest =>
        let bindings ← checkPattern program.enums caller pattern scrutinee
        requireType caller result (← inferType program caller allowMut (bindings ++ locals) body)
        checkArms program caller allowMut locals scrutinee result rest
  termination_by sizeOf arms
end

def checkFunction (program : MutProgram α) (fn : MutFunction α) : Except MutCheckError Unit := do
  for (_, type) in fn.params do
    (type.checkNames program.enums).mapError MutCheckError.invalidDeclarations
  (fn.result.checkNames program.enums).mapError MutCheckError.invalidDeclarations
  if let some name := findDuplicate (fn.params.map Prod.fst) [] then
    throw (.duplicateParameter fn.name name)
  requireType fn.name fn.result (← inferType program fn.name fn.isMutable fn.params fn.body)

def checkTableRow (program : MutProgram α) (table : MutTable α)
    (entry : MutConstant α × Nat) : Except MutCheckError Unit := do
  let (row, index) := entry
  if row.type ≠ table.rowType then
    throw (.tableRowType table.name index table.rowType row.type)
  if !row.wellFormed program.enums then throw (.malformedTableRow table.name index)

def checkTable (program : MutProgram α) (table : MutTable α) : Except MutCheckError Unit := do
  (table.rowType.checkNames program.enums).mapError MutCheckError.invalidDeclarations
  requirePointerFree program.enums s!"table '{table.name}'" table.rowType
  for entry in table.rows.zipIdx do checkTableRow program table entry

def checkMap [DecidableEq α] (program : MutProgram α) (map : MutMapDecl) :
    Except MutCheckError Unit := do
  for (_, type) in map.params do
    (type.checkNames program.enums).mapError MutCheckError.invalidDeclarations
  (map.result.checkNames program.enums).mapError MutCheckError.invalidDeclarations
  requirePointerFree program.enums s!"map '{map.name}' inputs" (.tuple (map.params.map Prod.snd))
  requirePointerFree program.enums s!"map '{map.name}' result" map.result
  if let some name := findDuplicate (map.params.map Prod.fst) [] then
    throw (.duplicateParameter map.name name)
  let some inputs := program.findTable? map.input | throw (.unknownTable map.name map.input)
  let some outputs := program.findTable? map.output | throw (.unknownTable map.name map.output)
  requireType map.name (.tuple (map.params.map Prod.snd)) inputs.rowType
  requireType map.name map.result outputs.rowType
  if inputs.rows.length != outputs.rows.length then
    throw (.tableLength map.name inputs.rows.length outputs.rows.length)
  if !decide inputs.rows.Nodup then throw (.duplicateInput map.name map.input)

def checkTables [DecidableEq α] (program : MutProgram α) : Except MutCheckError Unit := do
  if let some name := findDuplicate (program.tables.map (·.name)) [] then
    throw (.duplicateTable name)
  for table in program.tables do checkTable program table
  for map in program.maps do checkMap program map

/-- Validate an entry function: it must exist and every parameter type must be pointer-free
(rejecting both `ptr` and `mutPtr` in public inputs). -/
def checkEntryTypes (decls : MutDeclarations) (index : Nat) :
    List MutTy → Except MutCheckError Unit
  | [] => .ok ()
  | type :: rest =>
      if type.pointerFree decls then checkEntryTypes decls (index + 1) rest
      else .error (.pointerType s!"entry argument {index}" type)

def checkEntry (program : MutProgram α) (name : String) : Except MutCheckError Unit := do
  let some signature := program.findSignature? name | throw (.unknownFunction "<entry>" name)
  checkEntryTypes program.enums 0 (signature.params.map Prod.snd)

def typecheck [DecidableEq α] (program : MutProgram α) : Except MutCheckError Unit := do
  (checkMutDeclarations program.enums).mapError MutCheckError.invalidDeclarations
  if let some name := findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] then
    throw (.duplicateFunction name)
  checkTables program
  for fn in program.functions do checkFunction program fn

/-! ### Inversion & Soundness Lemmas -/

theorem requireType_ok {caller : String} {expected actual : MutTy}
    (checked : requireType caller expected actual = .ok ()) : expected = actual := by
  simpa [requireType] using checked

theorem checkHintType_ok {decls : MutDeclarations} {caller : String} {type result : MutTy}
    (checked : checkHintType decls caller type = .ok result) :
    result = type ∧ type.pointerFree decls = true := by
  cases names : type.checkNames decls with
  | error _ => simp [checkHintType, names, Except.mapError, bind, Except.bind] at checked
  | ok done =>
      cases done
      cases free : type.pointerFree decls <;>
        simp_all [checkHintType, requirePointerFree, Except.mapError, bind, Except.bind,
          pure, Except.pure]

theorem checkPattern_types {decls : MutDeclarations} {caller : String} {pattern : MutPattern α}
    {type : MutTy} {bindings : List (String × MutTy)}
    (checked : checkPattern decls caller pattern type = .ok bindings) :
    patternTypes decls caller pattern type = .ok bindings := by
  unfold checkPattern at checked
  obtain ⟨types, typed, rest⟩ := Aiur.except_bind_ok.mp checked
  split at rest
  · cases rest
  · simp only [Aiur.except_pure_ok] at rest
    subst bindings
    exact typed

theorem checkEntryTypes_ok (decls : MutDeclarations) (types : List MutTy) (index : Nat) :
    checkEntryTypes decls index types = .ok () ↔
      ∀ type ∈ types, type.pointerFree decls = true := by
  induction types generalizing index with
  | nil => simp [checkEntryTypes]
  | cons type rest ih =>
      cases free : type.pointerFree decls <;> simp [checkEntryTypes, free, ih]

theorem checkEntry_ok (program : MutProgram α) (name : String) :
    checkEntry program name = .ok () ↔
      ∃ signature, program.findSignature? name = some signature ∧
        ∀ type ∈ signature.params.map Prod.snd, type.pointerFree program.enums = true := by
  cases found : program.findSignature? name <;> simp [checkEntry, found, checkEntryTypes_ok]

theorem typecheck_declarations [DecidableEq α] {program : MutProgram α}
    (checked : typecheck program = .ok ()) :
    checkMutDeclarations program.enums = .ok () := by
  unfold typecheck at checked
  obtain ⟨_, declarations, _⟩ := Aiur.except_bind_ok.mp checked
  cases run : checkMutDeclarations program.enums with
  | error _ => simp [run, Except.mapError] at declarations
  | ok u => cases u; rfl

theorem typecheck_function_ok [DecidableEq α] {program : MutProgram α}
    (checked : typecheck program = .ok ())
    {fn : MutFunction α} (member : fn ∈ program.functions) :
    inferType program fn.name fn.isMutable fn.params fn.body = .ok fn.result := by
  unfold typecheck at checked
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp checked
  split at rest
  · cases rest
  · obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
    have body := Aiur.forIn_ok rest fn member
    unfold checkFunction at body
    obtain ⟨_, _, body⟩ := Aiur.except_bind_ok.mp body
    obtain ⟨_, _, body⟩ := Aiur.except_bind_ok.mp body
    split at body
    · cases body
    · obtain ⟨type, inferred, same⟩ := Aiur.except_bind_ok.mp body
      rw [← requireType_ok same] at inferred
      exact inferred

theorem inferTypes_length {program : MutProgram α} {caller : String} {allowMut : Bool}
    {locals : List (String × MutTy)} {exprs : List (MutExpr α)} {types : List MutTy}
    (checked : inferTypes program caller allowMut locals exprs = .ok types) :
    types.length = exprs.length := by
  induction exprs generalizing types with
  | nil => simp only [inferTypes, Aiur.except_pure_ok] at checked; subst types; rfl
  | cons expr exprs ih =>
      simp only [inferTypes] at checked
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp checked
      obtain ⟨_, tail, finished⟩ := Aiur.except_bind_ok.mp rest
      obtain rfl := Aiur.except_pure_ok.mp finished
      simp [ih tail]

theorem requireTypes_ok {caller : String} {expected actual : List MutTy}
    (length : expected.length = actual.length)
    (checked : (do for (e, a) in expected.zip actual do requireType caller e a :
      Except MutCheckError Unit) = .ok ()) :
    expected = actual := by
  have all := Aiur.forIn_ok checked
  have related : List.Forall₂ Eq expected actual := List.forall₂_iff_zip.mpr
    ⟨length, fun h => requireType_ok (all _ h)⟩
  simpa only [List.forall₂_eq_eq_eq] using related

/-- Effect-purity invariant: `expr` contains no direct RAM operations
(`alloc`, `read`, `write`, `allocSlice`, `sliceRead`, `sliceWrite`)
and every call targets a pure signature (`isMutable = false`). -/
def MutExpr.PureSafe (program : MutProgram α) : MutExpr α → Prop
  | .literal _ | .var _ => True
  | .tuple items | .construct _ _ items => ∀ e ∈ items, e.PureSafe program
  | .project v _ | .store v | .load v | .sliceLen v | .neg v | .hint _ v _ => v.PureSafe program
  | .alloc _ | .read _ | .write _ _
  | .allocSlice _ _ | .sliceRead _ _ | .sliceWrite _ _ _ => False
  | .letValue _ v b | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
      v.PureSafe program ∧ b.PureSafe program
  | .sliceSub s a l =>
      s.PureSafe program ∧ a.PureSafe program ∧ l.PureSafe program
  | .call name args =>
      (∀ sig, program.findSignature? name = some sig → sig.isMutable = false) ∧
        ∀ e ∈ args, e.PureSafe program
  | .matchValue s arms =>
      s.PureSafe program ∧ ∀ arm ∈ arms, arm.2.PureSafe program
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

theorem MutExpr.PureSafe.noMutOps {program : MutProgram α} :
    ∀ {expr : MutExpr α}, expr.PureSafe program → expr.noMutOps = true
  | .literal _, _ | .var _, _ => by simp [MutExpr.noMutOps]
  | .alloc _, safe | .read _, safe | .write _ _, safe
  | .allocSlice _ _, safe | .sliceRead _ _, safe | .sliceWrite _ _ _, safe => by
      simp [MutExpr.PureSafe] at safe
  | .project v _, safe | .store v, safe | .load v, safe | .sliceLen v, safe
  | .neg v, safe | .hint _ v _, safe => by
      simp only [MutExpr.noMutOps]
      exact MutExpr.PureSafe.noMutOps (by simpa [MutExpr.PureSafe] using safe)
  | .letValue _ v b, safe | .binary _ v b, safe | .assertEq _ v b, safe
  | .ptrEq v b, safe | .mutPtrEq v b, safe => by
      simp only [MutExpr.PureSafe] at safe
      simp [MutExpr.noMutOps, MutExpr.PureSafe.noMutOps safe.1, MutExpr.PureSafe.noMutOps safe.2]
  | .sliceSub s a l, safe => by
      simp only [MutExpr.PureSafe] at safe
      simp [MutExpr.noMutOps, MutExpr.PureSafe.noMutOps safe.1,
        MutExpr.PureSafe.noMutOps safe.2.1, MutExpr.PureSafe.noMutOps safe.2.2]
  | .tuple items, safe | .construct _ _ items, safe => by
      simp only [MutExpr.PureSafe] at safe
      simp only [MutExpr.noMutOps, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      intro e he
      exact MutExpr.PureSafe.noMutOps (safe e he)
  | .call _ args, safe => by
      simp only [MutExpr.PureSafe] at safe
      simp only [MutExpr.noMutOps, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      intro e he
      exact MutExpr.PureSafe.noMutOps (safe.2 e he)
  | .matchValue s arms, safe => by
      simp only [MutExpr.PureSafe] at safe
      simp only [MutExpr.noMutOps, Bool.and_eq_true, List.all_eq_true, List.mem_map, id_eq,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨MutExpr.PureSafe.noMutOps safe.1, fun arm harm => ?_⟩
      exact MutExpr.PureSafe.noMutOps (safe.2 arm harm)
termination_by expr _ => sizeOf expr
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp_wf; have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
       first
       | omega
       | (cases ‹MutPattern α × MutExpr α›; simp_all only [Prod.mk.sizeOf_spec]; omega))

mutual
  /-- Typechecking with `allowMut = false` guarantees the expression is effect-pure:
  no `alloc`/`read`/`write` and every callee signature has `isMutable = false`. -/
  theorem inferType_pure_safe {program : MutProgram α} {caller : String}
      {locals : List (String × MutTy)} :
      ∀ {expr : MutExpr α} {ty : MutTy},
        inferType program caller false locals expr = .ok ty → expr.PureSafe program
    | .literal _, _, _ | .var _, _, _ => by simp [MutExpr.PureSafe]
    | .alloc _, _, checked | .read _, _, checked | .write _ _, _, checked
    | .allocSlice _ _, _, checked | .sliceRead _ _, _, checked | .sliceWrite _ _ _, _, checked => by
        simp [inferType, bind, Except.bind] at checked
    | .sliceLen slice, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, sliceRun, _⟩ := Aiur.except_bind_ok.mp checked
        simpa [MutExpr.PureSafe] using inferType_pure_safe sliceRun
    | .sliceSub slice start len, _, checked => by
        simp only [inferType] at checked
        obtain ⟨sTy, sliceRun, rest⟩ := Aiur.except_bind_ok.mp checked
        cases sTy with
        | field | tuple _ | ptr _ | mutPtr _ | enum _ => cases rest
        | mutSlice target =>
            obtain ⟨_, startRun, rest⟩ := Aiur.except_bind_ok.mp rest
            obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
            obtain ⟨_, lenRun, _⟩ := Aiur.except_bind_ok.mp rest
            simp only [MutExpr.PureSafe]
            exact ⟨inferType_pure_safe sliceRun, inferType_pure_safe startRun, inferType_pure_safe lenRun⟩
    | .tuple items, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, itemsRun, _⟩ := Aiur.except_bind_ok.mp checked
        simpa [MutExpr.PureSafe] using inferTypes_pure_safe itemsRun
    | .construct name ctor args, _, checked => by
        simp only [inferType] at checked
        cases found : program.enums.findConstructor? name ctor with
        | none => simp [found] at checked
        | some defn =>
            simp only [found] at checked
            split at checked
            · simp [bind, Except.bind] at checked
            · obtain ⟨_, argsRun, _⟩ := Aiur.except_bind_ok.mp checked
              simpa [MutExpr.PureSafe] using inferTypes_pure_safe argsRun
    | .project value index, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, valRun, _⟩ := Aiur.except_bind_ok.mp checked
        simpa [MutExpr.PureSafe] using inferType_pure_safe valRun
    | .letValue pattern value body, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, valRun, rest⟩ := Aiur.except_bind_ok.mp checked
        obtain ⟨_, _, bodyRun⟩ := Aiur.except_bind_ok.mp rest
        simp only [MutExpr.PureSafe]
        exact ⟨inferType_pure_safe valRun, inferType_pure_safe bodyRun⟩
    | .store value, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, valRun, _⟩ := Aiur.except_bind_ok.mp checked
        simpa [MutExpr.PureSafe] using inferType_pure_safe valRun
    | .load pointer, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, ptrRun, _⟩ := Aiur.except_bind_ok.mp checked
        simpa [MutExpr.PureSafe] using inferType_pure_safe ptrRun
    | .hint type key _, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, keyRun, _⟩ := Aiur.except_bind_ok.mp checked
        simpa [MutExpr.PureSafe] using inferType_pure_safe keyRun
    | .neg value, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, valRun, _⟩ := Aiur.except_bind_ok.mp checked
        simpa [MutExpr.PureSafe] using inferType_pure_safe valRun
    | .binary _ left right, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, leftRun, rest⟩ := Aiur.except_bind_ok.mp checked
        obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨_, rightRun, _⟩ := Aiur.except_bind_ok.mp rest
        simp only [MutExpr.PureSafe]
        exact ⟨inferType_pure_safe leftRun, inferType_pure_safe rightRun⟩
    | .assertEq _ left right, _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, leftRun, rest⟩ := Aiur.except_bind_ok.mp checked
        obtain ⟨_, rightRun, _⟩ := Aiur.except_bind_ok.mp rest
        simp only [MutExpr.PureSafe]
        exact ⟨inferType_pure_safe leftRun, inferType_pure_safe rightRun⟩
    | .ptrEq left right, _, checked => by
        simp only [inferType] at checked
        obtain ⟨leftTy, leftRun, rest⟩ := Aiur.except_bind_ok.mp checked
        cases leftTy with
        | field | tuple _ | mutPtr _ | mutSlice _ | enum _ => cases rest
        | ptr target =>
            obtain ⟨_, rightRun, _⟩ := Aiur.except_bind_ok.mp rest
            simp only [MutExpr.PureSafe]
            exact ⟨inferType_pure_safe leftRun, inferType_pure_safe rightRun⟩
    | .mutPtrEq left right, _, checked => by
        simp only [inferType] at checked
        obtain ⟨leftTy, leftRun, rest⟩ := Aiur.except_bind_ok.mp checked
        cases leftTy with
        | field | tuple _ | ptr _ | mutSlice _ | enum _ => cases rest
        | mutPtr target =>
            obtain ⟨_, rightRun, _⟩ := Aiur.except_bind_ok.mp rest
            simp only [MutExpr.PureSafe]
            exact ⟨inferType_pure_safe leftRun, inferType_pure_safe rightRun⟩
    | .call name args, _, checked => by
        simp only [inferType] at checked
        cases found : program.findSignature? name with
        | none => simp [found] at checked
        | some sig =>
            simp only [found] at checked
            cases hmut : sig.isMutable with
            | true => simp [hmut, bind, Except.bind] at checked
            | false =>
                simp only [hmut, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at checked
                split at checked
                · simp [bind, Except.bind] at checked
                · obtain ⟨_, argsRun, _⟩ := Aiur.except_bind_ok.mp checked
                  simp only [MutExpr.PureSafe]
                  refine ⟨?_, inferTypes_pure_safe argsRun⟩
                  intro sig' hsig'
                  rw [found] at hsig'
                  cases hsig'
                  exact hmut
    | .matchValue scrutinee [], _, checked => by
        simp only [inferType] at checked
        obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp checked
        cases rest
    | .matchValue scrutinee ((pat, body) :: restArms), _, checked => by
        simp only [inferType] at checked
        obtain ⟨scrTy, scrRun, rest⟩ := Aiur.except_bind_ok.mp checked
        obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨resTy, bodyRun, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨_, armsRun, _⟩ := Aiur.except_bind_ok.mp rest
        have hscr := inferType_pure_safe scrRun
        have hbody := inferType_pure_safe bodyRun
        have harms := checkArms_pure_safe armsRun
        simp only [MutExpr.PureSafe]
        refine ⟨hscr, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hbody
        · exact harms a ha
  termination_by expr _ _ => sizeOf expr

  theorem inferTypes_pure_safe {program : MutProgram α} {caller : String}
      {locals : List (String × MutTy)} :
      ∀ {exprs : List (MutExpr α)} {tys : List MutTy},
        inferTypes program caller false locals exprs = .ok tys →
        ∀ e ∈ exprs, e.PureSafe program
    | [], _, _ => by simp
    | expr :: rest, _, checked => by
        simp only [inferTypes] at checked
        obtain ⟨_, headRun, restRun⟩ := Aiur.except_bind_ok.mp checked
        obtain ⟨_, tailRun, _⟩ := Aiur.except_bind_ok.mp restRun
        have hhead := inferType_pure_safe headRun
        have htail := inferTypes_pure_safe tailRun
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hhead
        · exact htail e he
  termination_by exprs _ _ => sizeOf exprs

  theorem checkArms_pure_safe {program : MutProgram α} {caller : String}
      {locals : List (String × MutTy)} {scrTy resTy : MutTy} :
      ∀ {arms : List (MutPattern α × MutExpr α)},
        checkArms program caller false locals scrTy resTy arms = .ok () →
        ∀ arm ∈ arms, arm.2.PureSafe program
    | [], _ => by simp
    | (pat, body) :: rest, checked => by
        simp only [checkArms] at checked
        obtain ⟨_, _, restRun⟩ := Aiur.except_bind_ok.mp checked
        obtain ⟨_, bodyRun, restRun⟩ := Aiur.except_bind_ok.mp restRun
        obtain ⟨_, _, tailRun⟩ := Aiur.except_bind_ok.mp restRun
        have hbody := inferType_pure_safe bodyRun
        have htail := checkArms_pure_safe tailRun
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hbody
        · exact htail a ha
  termination_by arms _ => sizeOf arms
end

/-- Pure functions contain no direct RAM operations (`alloc`, `read`, `write`). -/
theorem inferType_pure_no_mut_ops {program : MutProgram α} {caller : String}
    {locals : List (String × MutTy)} {expr : MutExpr α} {ty : MutTy}
    (checked : inferType program caller false locals expr = .ok ty) :
    expr.noMutOps = true :=
  (inferType_pure_safe checked).noMutOps

@[simp] theorem MutConstant.toExpr_pureSafe (program : MutProgram α) (value : MutConstant α) :
    value.toExpr.PureSafe program := by
  cases value with
  | field => simp [MutConstant.toExpr, MutExpr.PureSafe]
  | ptr _ addr => exact Empty.elim addr
  | mutPtr _ addr => exact Empty.elim addr
  | mutSlice _ base _ => exact Empty.elim base
  | tuple items | construct _ _ items =>
      simp only [MutConstant.toExpr, MutExpr.PureSafe, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      intro item _
      exact MutConstant.toExpr_pureSafe program item
termination_by sizeOf value

@[simp] theorem MutConstant.toExpr_noHints (value : MutConstant α) :
    value.toExpr.noHints = true := by
  cases value with
  | field => simp [MutConstant.toExpr, MutExpr.noHints]
  | ptr _ addr => exact Empty.elim addr
  | mutPtr _ addr => exact Empty.elim addr
  | mutSlice _ base _ => exact Empty.elim base
  | tuple items | construct _ _ items =>
      simp only [MutConstant.toExpr, MutExpr.noHints, List.map_map, List.all_map, List.all_eq_true]
      intro item _
      exact MutConstant.toExpr_noHints item
termination_by sizeOf value

end Aiur.Mutable
