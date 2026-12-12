import Aiur.Declarations
import Aiur.TableUniqueness
import Std.Data.HashMap
import Std.Data.HashSet

namespace Aiur

inductive CheckError where
  | invalidDeclarations (error : DeclError)
  | pointerType (context : String) (type : Ty)
  | unknownConstructor (enumName constructor : String)
  | constructorArity (enumName constructor : String) (expected actual : Nat)
  | duplicateFunction (name : String)
  | duplicateParameter (function name : String)
  | duplicateBinding (function name : String)
  | unboundVariable (function name : String)
  | unknownFunction (caller callee : String)
  | arityMismatch (caller callee : String) (expected actual : Nat)
  | typeMismatch (function : String) (expected actual : Ty)
  | expectedPointer (function : String)
  | expectedTuple (function : String)
  | tupleArity (function : String) (expected actual : Nat)
  | projectionBounds (function : String) (index size : Nat)
  | emptyMatch (function : String)
  | duplicateTable (name : String)
  | unknownTable (map table : String)
  | malformedTableRow (table : String) (index : Nat)
  | tableRowType (table : String) (index : Nat) (expected actual : Ty)
  | tableLength (map : String) (inputs outputs : Nat)
  | duplicateInput (map table : String)
  deriving Repr, BEq, DecidableEq

instance : ToString CheckError where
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
    | .expectedPointer fn => s!"expected a pointer in function '{fn}'"
    | .expectedTuple fn => s!"expected a tuple in function '{fn}'"
    | .tupleArity fn expected actual =>
        s!"tuple pattern in function '{fn}' has {actual} components; expected {expected}"
    | .projectionBounds fn index size =>
        s!"tuple projection .{index} is out of bounds for size {size} in function '{fn}'"
    | .emptyMatch fn => s!"empty match in function '{fn}'"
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

def requireType (caller : String) (expected actual : Ty) : Except CheckError Unit :=
  if expected = actual then .ok () else .error (.typeMismatch caller expected actual)

/-- Check the declared type even when no value or table row is supplied. -/
def requirePointerFree (decls : Declarations) (context : String) (type : Ty) : Except CheckError Unit :=
  if type.pointerFree decls then .ok () else .error (.pointerType context type)

def checkHintType (decls : Declarations) (caller : String) (type : Ty) : Except CheckError Ty := do
  (type.checkNames decls).mapError CheckError.invalidDeclarations
  requirePointerFree decls s!"hint in '{caller}'" type
  return type

mutual
  def patternTypes (decls : Declarations) (caller : String) (pattern : Pattern α) (type : Ty) :
      Except CheckError (List (String × Ty)) := do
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

  def patternTypesList (decls : Declarations) (caller : String) (patterns : List (Pattern α)) (types : List Ty) :
      Except CheckError (List (String × Ty)) := do
    match patterns, types with
    | [], [] => return []
    | pattern :: patterns, type :: types =>
        return (← patternTypes decls caller pattern type) ++ (← patternTypesList decls caller patterns types)
    | _, _ => throw (.tupleArity caller types.length patterns.length)
  termination_by sizeOf patterns
end

def checkPattern (decls : Declarations) (caller : String) (pattern : Pattern α) (type : Ty) :
    Except CheckError (List (String × Ty)) := do
  let bindings ← patternTypes decls caller pattern type
  if let some name := findDuplicate (bindings.map Prod.fst) [] then
    throw (.duplicateBinding caller name)
  return bindings

mutual
  def inferType (program : Program α) (caller : String) (locals : List (String × Ty))
      (expr : Expr α) : Except CheckError Ty := do
    match expr with
    | .literal _ => return .field
    | .var name =>
        let some (_, type) := locals.find? (·.1 == name) | throw (.unboundVariable caller name)
        return type
    | .tuple items => return .tuple (← inferTypes program caller locals items)
    | .construct name ctor args =>
        let some definition := program.enums.findConstructor? name ctor
          | throw (.unknownConstructor name ctor)
        if args.length != definition.fields.length then
          throw (.constructorArity name ctor definition.fields.length args.length)
        let types ← inferTypes program caller locals args
        for (expected, actual) in definition.fields.zip types do
          requireType caller expected actual
        return .enum name
    | .project value index =>
        let .tuple types ← inferType program caller locals value | throw (.expectedTuple caller)
        let some type := types[index]? | throw (.projectionBounds caller index types.length)
        return type
    | .letValue pattern value body =>
        let type ← inferType program caller locals value
        let bindings ← checkPattern program.enums caller pattern type
        inferType program caller (bindings ++ locals) body
    | .store value => return .ptr (← inferType program caller locals value)
    | .load pointer =>
        let .ptr target ← inferType program caller locals pointer | throw (.expectedPointer caller)
        return target
    | .hint type key channel =>
        let keyType ← inferType program caller locals key
        requirePointerFree program.enums s!"hint key in '{caller}'" keyType
        checkHintType program.enums caller type
    | .neg value =>
        requireType caller .field (← inferType program caller locals value)
        return .field
    | .assertEq _ left right =>
        let type ← inferType program caller locals left
        requireType caller type (← inferType program caller locals right)
        if !type.pointerFree program.enums then throw (.pointerType "assert_eq!" type)
        return .tuple []
    | .ptrEq left right =>
        let .ptr target ← inferType program caller locals left | throw (.expectedPointer caller)
        requireType caller (.ptr target) (← inferType program caller locals right)
        return .field
    | .binary _ left right =>
        requireType caller .field (← inferType program caller locals left)
        requireType caller .field (← inferType program caller locals right)
        return .field
    | .call name args =>
        let some fn := program.findSignature? name | throw (.unknownFunction caller name)
        if fn.params.length != args.length then
          throw (.arityMismatch caller name fn.params.length args.length)
        let types ← inferTypes program caller locals args
        for (expected, actual) in (fn.params.map Prod.snd).zip types do
          requireType caller expected actual
        return fn.result
    | .matchValue scrutinee arms =>
        let type ← inferType program caller locals scrutinee
        match arms with
        | [] => throw (.emptyMatch caller)
        | (pattern, body) :: rest =>
            let bindings ← checkPattern program.enums caller pattern type
            let result ← inferType program caller (bindings ++ locals) body
            checkArms program caller locals type result rest
            return result
  termination_by sizeOf expr

  def inferTypes (program : Program α) (caller : String) (locals : List (String × Ty))
      (exprs : List (Expr α)) : Except CheckError (List Ty) := do
    match exprs with
    | [] => return []
    | expr :: rest =>
        return (← inferType program caller locals expr) :: (← inferTypes program caller locals rest)
  termination_by sizeOf exprs

  def checkArms (program : Program α) (caller : String) (locals : List (String × Ty))
      (scrutinee result : Ty) (arms : List (Pattern α × Expr α)) : Except CheckError Unit := do
    match arms with
    | [] => return ()
    | (pattern, body) :: rest =>
        let bindings ← checkPattern program.enums caller pattern scrutinee
        requireType caller result (← inferType program caller (bindings ++ locals) body)
        checkArms program caller locals scrutinee result rest
  termination_by sizeOf arms
end

def checkFunction (program : Program α) (fn : Function α) : Except CheckError Unit := do
  for (_, type) in fn.params do
    (type.checkNames program.enums).mapError CheckError.invalidDeclarations
  (fn.result.checkNames program.enums).mapError CheckError.invalidDeclarations
  if let some name := findDuplicate (fn.params.map Prod.fst) [] then
    throw (.duplicateParameter fn.name name)
  requireType fn.name fn.result (← inferType program fn.name fn.params fn.body)

def checkTableRow (program : Program α) (table : Table α)
    (entry : Constant α × Nat) : Except CheckError Unit := do
  let (row, index) := entry
  if row.type ≠ table.rowType then
    throw (.tableRowType table.name index table.rowType row.type)
  if !row.wellFormed program.enums then throw (.malformedTableRow table.name index)

def checkTable (program : Program α) (table : Table α) : Except CheckError Unit := do
  (table.rowType.checkNames program.enums).mapError CheckError.invalidDeclarations
  requirePointerFree program.enums s!"table '{table.name}'" table.rowType
  for entry in table.rows.zipIdx do checkTableRow program table entry

def checkMap [DecidableEq α] (program : Program α) (map : MapDecl) : Except CheckError Unit := do
  for (_, type) in map.params do
    (type.checkNames program.enums).mapError CheckError.invalidDeclarations
  (map.result.checkNames program.enums).mapError CheckError.invalidDeclarations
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
  if !tableRowsNodup inputs.rows then throw (.duplicateInput map.name map.input)

def checkTables [DecidableEq α] (program : Program α) : Except CheckError Unit := do
  if let some name := findDuplicate (program.tables.map (·.name)) [] then
    throw (.duplicateTable name)
  for table in program.tables do checkTable program table
  for map in program.maps do checkMap program map

def typecheck [DecidableEq α] (program : Program α) : Except CheckError Unit := do
  (checkDeclarations program.enums).mapError CheckError.invalidDeclarations
  if let some name := findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] then
    throw (.duplicateFunction name)
  checkTables program
  for fn in program.functions do checkFunction program fn

/-! ## Certified Fast Typechecking (`@[csimp]` & Table-Reuse Lemmas) -/

private def findDuplicateAux (names : List String) (seen : Std.HashSet String) : Option String :=
  match names with
  | [] => none
  | name :: rest =>
      if seen.contains name then some name else findDuplicateAux rest (seen.insert name)

private theorem findDuplicateAux_eq (names seenList : List String) (seen : Std.HashSet String)
    (h : ∀ s, seen.contains s = decide (s ∈ seenList)) :
    findDuplicateAux names seen = findDuplicate names seenList := by
  induction names generalizing seenList seen with
  | nil => rfl
  | cons name rest ih =>
      unfold findDuplicateAux findDuplicate
      rw [h name]
      by_cases hm : name ∈ seenList
      · simp [hm]
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply ih (name :: seenList) (seen.insert name)
        intro s
        rw [Std.HashSet.contains_insert, h s]
        by_cases hs : name = s
        · subst hs; simp
        · have h1 : (name == s) = false := beq_false_of_ne hs
          simp [h1, List.mem_cons, Ne.symm hs]

private def findDuplicateFast (names seen : List String) : Option String :=
  findDuplicateAux names (seen.foldl (fun acc s => acc.insert s) {})

@[csimp] theorem findDuplicate_eq_fast : @findDuplicate = @findDuplicateFast := by
  funext names seen
  symm
  apply findDuplicateAux_eq
  intro s
  have fold_mem : ∀ (xs : List String) (m : Std.HashSet String),
      (xs.foldl (fun acc x => acc.insert x) m).contains s = (m.contains s || decide (s ∈ xs)) := by
    intro xs
    induction xs with
    | nil => intro m; simp
    | cons x rest ih =>
        intro m
        simp only [List.foldl_cons, ih, Std.HashSet.contains_insert]
        by_cases hx : x = s
        · subst hx; simp
        · have h1 : (x == s) = false := beq_false_of_ne hx
          simp [h1, List.mem_cons, Ne.symm hx]
  simpa using fold_mem seen {}

/-- Pre-indexed signature map matching `Program.findSignature?` in O(1). -/
def signatureMap (program : Program α) : Std.HashMap String Signature :=
  let m := program.maps.foldr (fun map acc => acc.insert map.name ⟨map.params, map.result⟩) {}
  program.functions.foldr (fun fn acc => acc.insert fn.name ⟨fn.params, fn.result⟩) m

private theorem foldr_map_sig (maps : List MapDecl) (k : String) :
    (maps.foldr (fun map acc => acc.insert map.name ⟨map.params, map.result⟩)
      ({} : Std.HashMap String Signature))[k]? =
    (maps.find? (·.name == k)).map fun map => ⟨map.params, map.result⟩ := by
  induction maps with
  | nil => simp
  | cons map rest ih =>
      simp only [List.foldr_cons, List.find?_cons, Std.HashMap.getElem?_insert]
      by_cases h : map.name = k
      · subst h; simp
      · have h1 : (map.name == k) = false := beq_false_of_ne h
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem signatureMap_getElem?_eq (program : Program α) (k : String) :
    (signatureMap program)[k]? = program.findSignature? k := by
  unfold signatureMap Program.findSignature? Program.findFunction? Program.findMap?
  induction program.functions with
  | nil => simpa using foldr_map_sig program.maps k
  | cons fn rest ih =>
      simp only [List.foldr_cons, List.find?_cons, Std.HashMap.getElem?_insert]
      by_cases h : fn.name = k
      · subst h; simp
      · have h1 : (fn.name == k) = false := beq_false_of_ne h
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ih

mutual
  def inferTypeFast (program : Program α) (sigMap : Std.HashMap String Signature)
      (caller : String) (locals : List (String × Ty)) (expr : Expr α) : Except CheckError Ty := do
    match expr with
    | .literal _ => return .field
    | .var name =>
        let some (_, type) := locals.find? (·.1 == name) | throw (.unboundVariable caller name)
        return type
    | .tuple items => return .tuple (← inferTypesFast program sigMap caller locals items)
    | .construct name ctor args =>
        let some definition := program.enums.findConstructor? name ctor
          | throw (.unknownConstructor name ctor)
        if args.length != definition.fields.length then
          throw (.constructorArity name ctor definition.fields.length args.length)
        let types ← inferTypesFast program sigMap caller locals args
        for (expected, actual) in definition.fields.zip types do
          requireType caller expected actual
        return .enum name
    | .project value index =>
        let .tuple types ← inferTypeFast program sigMap caller locals value | throw (.expectedTuple caller)
        let some type := types[index]? | throw (.projectionBounds caller index types.length)
        return type
    | .letValue pattern value body =>
        let type ← inferTypeFast program sigMap caller locals value
        let bindings ← checkPattern program.enums caller pattern type
        inferTypeFast program sigMap caller (bindings ++ locals) body
    | .store value => return .ptr (← inferTypeFast program sigMap caller locals value)
    | .load pointer =>
        let .ptr target ← inferTypeFast program sigMap caller locals pointer | throw (.expectedPointer caller)
        return target
    | .hint type key _ =>
        let keyType ← inferTypeFast program sigMap caller locals key
        requirePointerFree program.enums s!"hint key in '{caller}'" keyType
        checkHintType program.enums caller type
    | .neg value =>
        requireType caller .field (← inferTypeFast program sigMap caller locals value)
        return .field
    | .assertEq _ left right =>
        let type ← inferTypeFast program sigMap caller locals left
        requireType caller type (← inferTypeFast program sigMap caller locals right)
        if !type.pointerFree program.enums then throw (.pointerType "assert_eq!" type)
        return .tuple []
    | .ptrEq left right =>
        let .ptr target ← inferTypeFast program sigMap caller locals left | throw (.expectedPointer caller)
        requireType caller (.ptr target) (← inferTypeFast program sigMap caller locals right)
        return .field
    | .binary _ left right =>
        requireType caller .field (← inferTypeFast program sigMap caller locals left)
        requireType caller .field (← inferTypeFast program sigMap caller locals right)
        return .field
    | .call name args =>
        let some fn := sigMap[name]? | throw (.unknownFunction caller name)
        if fn.params.length != args.length then
          throw (.arityMismatch caller name fn.params.length args.length)
        let types ← inferTypesFast program sigMap caller locals args
        for (expected, actual) in (fn.params.map Prod.snd).zip types do
          requireType caller expected actual
        return fn.result
    | .matchValue scrutinee arms =>
        let type ← inferTypeFast program sigMap caller locals scrutinee
        match arms with
        | [] => throw (.emptyMatch caller)
        | (pattern, body) :: rest =>
            let bindings ← checkPattern program.enums caller pattern type
            let result ← inferTypeFast program sigMap caller (bindings ++ locals) body
            checkArmsFast program sigMap caller locals type result rest
            return result
  termination_by sizeOf expr

  def inferTypesFast (program : Program α) (sigMap : Std.HashMap String Signature)
      (caller : String) (locals : List (String × Ty)) (exprs : List (Expr α)) : Except CheckError (List Ty) := do
    match exprs with
    | [] => return []
    | expr :: rest =>
        return (← inferTypeFast program sigMap caller locals expr) ::
          (← inferTypesFast program sigMap caller locals rest)
  termination_by sizeOf exprs

  def checkArmsFast (program : Program α) (sigMap : Std.HashMap String Signature)
      (caller : String) (locals : List (String × Ty)) (scrutinee result : Ty)
      (arms : List (Pattern α × Expr α)) : Except CheckError Unit := do
    match arms with
    | [] => return ()
    | (pattern, body) :: rest =>
        let bindings ← checkPattern program.enums caller pattern scrutinee
        requireType caller result (← inferTypeFast program sigMap caller (bindings ++ locals) body)
        checkArmsFast program sigMap caller locals scrutinee result rest
  termination_by sizeOf arms
end

mutual
  theorem inferTypeFast_eq {program : Program α} {sigMap : Std.HashMap String Signature}
      (hsig : ∀ k, sigMap[k]? = program.findSignature? k) (caller : String)
      (locals : List (String × Ty)) (expr : Expr α) :
      inferTypeFast program sigMap caller locals expr = inferType program caller locals expr := by
    cases expr with
    | literal _ | var _ => simp only [inferTypeFast, inferType]
    | tuple items =>
        simp only [inferTypeFast, inferType, inferTypesFast_eq hsig caller locals items]
    | construct name ctor args =>
        simp only [inferTypeFast, inferType, inferTypesFast_eq hsig caller locals args]
    | project value index =>
        simp only [inferTypeFast, inferType, inferTypeFast_eq hsig caller locals value]
    | letValue pat value body =>
        simp only [inferTypeFast, inferType, inferTypeFast_eq hsig caller locals value]
        congr 1; funext type; congr 1; funext bindings
        exact inferTypeFast_eq hsig caller (bindings ++ locals) body
    | store value =>
        simp only [inferTypeFast, inferType, inferTypeFast_eq hsig caller locals value]
    | load pointer =>
        simp only [inferTypeFast, inferType, inferTypeFast_eq hsig caller locals pointer]
    | hint type key _ =>
        simp only [inferTypeFast, inferType, inferTypeFast_eq hsig caller locals key]
    | neg value =>
        simp only [inferTypeFast, inferType, inferTypeFast_eq hsig caller locals value]
    | assertEq _ left right =>
        simp only [inferTypeFast, inferType,
          inferTypeFast_eq hsig caller locals left,
          inferTypeFast_eq hsig caller locals right]
    | ptrEq left right =>
        simp only [inferTypeFast, inferType,
          inferTypeFast_eq hsig caller locals left,
          inferTypeFast_eq hsig caller locals right]
    | binary _ left right =>
        simp only [inferTypeFast, inferType,
          inferTypeFast_eq hsig caller locals left,
          inferTypeFast_eq hsig caller locals right]
    | call name args =>
        simp only [inferTypeFast, inferType, hsig name, inferTypesFast_eq hsig caller locals args]
    | matchValue scrutinee arms =>
        simp only [inferTypeFast, inferType, inferTypeFast_eq hsig caller locals scrutinee]
        cases arms with
        | nil => rfl
        | cons arm rest =>
            rcases arm with ⟨pat, body⟩
            congr 1; funext type
            dsimp only
            congr 1; funext bindings
            rw [inferTypeFast_eq hsig caller (bindings ++ locals) body]
            congr 1; funext result
            rw [checkArmsFast_eq hsig caller locals type result rest]
  termination_by sizeOf expr

  theorem inferTypesFast_eq {program : Program α} {sigMap : Std.HashMap String Signature}
      (hsig : ∀ k, sigMap[k]? = program.findSignature? k) (caller : String)
      (locals : List (String × Ty)) (exprs : List (Expr α)) :
      inferTypesFast program sigMap caller locals exprs = inferTypes program caller locals exprs := by
    cases exprs with
    | nil => simp only [inferTypesFast, inferTypes]
    | cons expr rest =>
        simp only [inferTypesFast, inferTypes,
          inferTypeFast_eq hsig caller locals expr,
          inferTypesFast_eq hsig caller locals rest]
  termination_by sizeOf exprs

  theorem checkArmsFast_eq {program : Program α} {sigMap : Std.HashMap String Signature}
      (hsig : ∀ k, sigMap[k]? = program.findSignature? k) (caller : String)
      (locals : List (String × Ty)) (scrutinee result : Ty)
      (arms : List (Pattern α × Expr α)) :
      checkArmsFast program sigMap caller locals scrutinee result arms =
      checkArms program caller locals scrutinee result arms := by
    cases arms with
    | nil => simp only [checkArmsFast, checkArms]
    | cons arm rest =>
        rcases arm with ⟨pat, body⟩
        simp only [checkArmsFast, checkArms]
        congr 1; funext bindings
        rw [inferTypeFast_eq hsig caller (bindings ++ locals) body]
        congr 1; funext t; congr 1; funext _
        exact checkArmsFast_eq hsig caller locals scrutinee result rest
  termination_by sizeOf arms
end

private def runTasks {ε : Type} : List (Task (Except ε Unit)) → Except ε Unit
  | [] => .ok ()
  | t :: ts => match t.get with
      | .error e => .error e
      | .ok () => runTasks ts

/-- Execute independent `Except ε Unit` checks in parallel while preserving exact
left-to-right first-error semantics. -/
def parFor {α ε : Type} (f : α → Except ε Unit) (xs : List α) : Except ε Unit :=
  runTasks (xs.map fun x => Task.spawn (prio := .default) fun _ => f x)

theorem parFor_eq {α ε : Type} (f : α → Except ε Unit) (xs : List α) :
    parFor f xs = (do for x in xs do f x : Except ε Unit) := by
  unfold parFor
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, runTasks, List.forIn_cons]
      have hget : (Task.spawn (prio := .default) fun _ => f x).get = f x := rfl
      rw [hget]
      cases hfx : f x with
      | error e => simp [bind, Except.bind]
      | ok u => cases u; simpa [bind, Except.bind, pure, Except.pure] using ih

private def NodupCacheValid [DecidableEq α] (program : Program α) (nodupOk : Std.HashSet String) : Prop :=
  ∀ tname, nodupOk.contains tname = true →
    ∀ t, program.findTable? tname = some t → tableRowsNodup t.rows = true

private def checkMapCachedWith [DecidableEq α] (nodup : List (Constant α) → Bool)
    (program : Program α) (nodupOk : Std.HashSet String) (map : MapDecl) :
    Except CheckError (Std.HashSet String) := do
  for (_, type) in map.params do
    (type.checkNames program.enums).mapError CheckError.invalidDeclarations
  (map.result.checkNames program.enums).mapError CheckError.invalidDeclarations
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
  if nodupOk.contains map.input then
    return nodupOk
  else if !nodup inputs.rows then
    throw (.duplicateInput map.name map.input)
  else
    return nodupOk.insert map.input

private def ResultRel {ε γ : Type} (P : γ → Prop) (lhs : Except ε γ) (rhs : Except ε Unit) : Prop :=
  match lhs with
  | .error e => rhs = .error e
  | .ok c => rhs = .ok () ∧ P c

private theorem ResultRel.bind {ε α γ : Type} {P : γ → Prop}
    {x : Except ε α} {f : α → Except ε γ} {g : α → Except ε Unit}
    (h : ∀ a, ResultRel P (f a) (g a)) :
    ResultRel P (x >>= f) (x >>= g) := by
  cases x with
  | error e => rfl
  | ok a => exact h a

private theorem checkMapCachedWith_spec [DecidableEq α] (nodup : List (Constant α) → Bool)
    (hnodup : ∀ rows, nodup rows = tableRowsNodup rows)
    (program : Program α) (nodupOk : Std.HashSet String) (hinv : NodupCacheValid program nodupOk)
    (map : MapDecl) :
    ResultRel (NodupCacheValid program)
      (checkMapCachedWith nodup program nodupOk map) (checkMap program map) := by
  unfold checkMapCachedWith checkMap
  apply ResultRel.bind; intro _
  apply ResultRel.bind; intro _
  apply ResultRel.bind; intro _
  apply ResultRel.bind; intro _
  dsimp only
  cases findDuplicate (map.params.map Prod.fst) [] with
  | some _ => rfl
  | none =>
      dsimp only
      cases hin : program.findTable? map.input with
      | none => rfl
      | some inputs =>
          cases hout : program.findTable? map.output with
          | none => rfl
          | some outputs =>
              apply ResultRel.bind; intro _
              apply ResultRel.bind; intro _
              apply ResultRel.bind; intro _
              by_cases hlen : (inputs.rows.length != outputs.rows.length) = true
              · simp [ResultRel, hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
              · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure]
                cases hc : nodupOk.contains map.input with
                | true =>
                    have hn : tableRowsNodup inputs.rows = true := hinv map.input hc inputs hin
                    rw [hn]
                    simp [ResultRel, hinv, pure, Except.pure]
                | false =>
                    rw [hnodup inputs.rows]
                    cases hn : tableRowsNodup inputs.rows with
                    | false => simp [ResultRel, hn, throw, throwThe, MonadExceptOf.throw]
                    | true =>
                        simp only [ResultRel, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          pure, Except.pure, true_and]
                        intro tname hmem t ht
                        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hmem
                        rcases hmem with rfl | hprev
                        · rw [hin] at ht; cases ht; exact hn
                        · exact hinv tname hprev t ht

private def checkMapsCachedWith [DecidableEq α] (nodup : List (Constant α) → Bool)
    (program : Program α) (nodupOk : Std.HashSet String) : List MapDecl → Except CheckError Unit
  | [] => .ok ()
  | map :: rest => do
      let nodupOk' ← checkMapCachedWith nodup program nodupOk map
      checkMapsCachedWith nodup program nodupOk' rest

private theorem checkMapsCachedWith_eq [DecidableEq α] (nodup : List (Constant α) → Bool)
    (hnodup : ∀ rows, nodup rows = tableRowsNodup rows)
    (program : Program α) (nodupOk : Std.HashSet String) (hinv : NodupCacheValid program nodupOk)
    (maps : List MapDecl) :
    checkMapsCachedWith nodup program nodupOk maps =
      (do for map in maps do checkMap program map : Except CheckError Unit) := by
  induction maps generalizing nodupOk with
  | nil => rfl
  | cons map rest ih =>
      simp only [checkMapsCachedWith, List.forIn_cons]
      have hspec := checkMapCachedWith_spec nodup hnodup program nodupOk hinv map
      unfold ResultRel at hspec
      cases hrun : checkMapCachedWith nodup program nodupOk map with
      | error e =>
          rw [hrun] at hspec
          simp [hspec, bind, Except.bind]
      | ok nodupOk' =>
          rw [hrun] at hspec
          simp only [hspec.1, bind, Except.bind, pure, Except.pure]
          exact ih nodupOk' hspec.2

private def checkTablesWith [DecidableEq α] (nodup : List (Constant α) → Bool)
    (program : Program α) : Except CheckError Unit := do
  if let some name := findDuplicate (program.tables.map (·.name)) [] then
    throw (.duplicateTable name)
  parFor (checkTable program) program.tables
  checkMapsCachedWith nodup program {} program.maps

private theorem except_bind_pure_bind {ε β : Type} (x : Except ε Unit) (g : Unit → Except ε β) :
    ((x >>= fun _ => (pure () : Except ε Unit)) >>= g) = (x >>= g) := by
  cases x with
  | error _ => rfl
  | ok u => cases u; rfl

private theorem checkTablesWith_eq [DecidableEq α] (nodup : List (Constant α) → Bool)
    (hnodup : ∀ rows, nodup rows = tableRowsNodup rows) (program : Program α) :
    checkTablesWith nodup program = checkTables program := by
  unfold checkTablesWith checkTables
  rw [parFor_eq, checkMapsCachedWith_eq nodup hnodup program {} (fun _ h => by simp at h) program.maps]
  dsimp only
  cases findDuplicate (program.tables.map (·.name)) [] with
  | some _ => rfl
  | none =>
      dsimp only
      exact except_bind_pure_bind (ε := CheckError) _ _

private def checkTablesFast [DecidableEq α] (program : Program α) : Except CheckError Unit :=
  checkTablesWith tableRowsNodup program

private theorem checkTablesFast_eq [DecidableEq α] (program : Program α) :
    checkTablesFast program = checkTables program :=
  checkTablesWith_eq tableRowsNodup (fun _ => rfl) program

@[csimp] theorem checkTables_eq_fast : @checkTables = @checkTablesFast := by
  funext α inst program
  exact (checkTablesFast_eq program).symm

/-- `checkTables` using an `O(N)` keyed table-row uniqueness check (`tableRowsNodupByKey key`). -/
def checkTablesWithKey [DecidableEq α] (key : α → Nat) (program : Program α) :
    Except CheckError Unit :=
  checkTablesWith (tableRowsNodupByKey key) program

theorem checkTablesWithKey_eq [DecidableEq α] (key : α → Nat) (program : Program α) :
    checkTablesWithKey key program = checkTables program :=
  checkTablesWith_eq (tableRowsNodupByKey key) (fun rows => by simp) program

def checkFunctionFast (program : Program α) (sigMap : Std.HashMap String Signature)
    (fn : Function α) : Except CheckError Unit := do
  for (_, type) in fn.params do
    (type.checkNames program.enums).mapError CheckError.invalidDeclarations
  (fn.result.checkNames program.enums).mapError CheckError.invalidDeclarations
  if let some name := findDuplicate (fn.params.map Prod.fst) [] then
    throw (.duplicateParameter fn.name name)
  requireType fn.name fn.result (← inferTypeFast program sigMap fn.name fn.params fn.body)

theorem checkFunctionFast_eq {program : Program α} {sigMap : Std.HashMap String Signature}
    (hsig : ∀ k, sigMap[k]? = program.findSignature? k) (fn : Function α) :
    checkFunctionFast program sigMap fn = checkFunction program fn := by
  unfold checkFunctionFast checkFunction
  rw [inferTypeFast_eq hsig]

private def typecheckFast [DecidableEq α] (program : Program α) : Except CheckError Unit := do
  (checkDeclarations program.enums).mapError CheckError.invalidDeclarations
  if let some name := findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] then
    throw (.duplicateFunction name)
  checkTablesFast program
  let sigMap := signatureMap program
  parFor (checkFunctionFast program sigMap) program.functions

@[csimp] theorem typecheck_eq_fast : @typecheck = @typecheckFast := by
  funext α inst program
  unfold typecheck typecheckFast
  rw [checkTablesFast_eq]
  have hfn : parFor (checkFunctionFast program (signatureMap program)) program.functions =
      (do for fn in program.functions do checkFunction program fn : Except CheckError Unit) := by
    rw [parFor_eq]
    have hfun : checkFunctionFast program (signatureMap program) = checkFunction program :=
      funext fun fn => checkFunctionFast_eq (signatureMap_getElem?_eq program) fn
    rw [hfun]
  rw [hfn]

/-- `typecheck` using an `O(N)` keyed table-row uniqueness check (`tableRowsNodupByKey key`). -/
def typecheckWithKey [DecidableEq α] (key : α → Nat) (program : Program α) :
    Except CheckError Unit := do
  (checkDeclarations program.enums).mapError CheckError.invalidDeclarations
  if let some name := findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] then
    throw (.duplicateFunction name)
  checkTablesWithKey key program
  let sigMap := signatureMap program
  parFor (checkFunctionFast program sigMap) program.functions

theorem typecheckWithKey_eq [DecidableEq α] (key : α → Nat) (program : Program α) :
    typecheckWithKey key program = typecheck program := by
  unfold typecheckWithKey typecheck
  rw [checkTablesWithKey_eq]
  have hfn : parFor (checkFunctionFast program (signatureMap program)) program.functions =
      (do for fn in program.functions do checkFunction program fn : Except CheckError Unit) := by
    rw [parFor_eq]
    have hfun : checkFunctionFast program (signatureMap program) = checkFunction program :=
      funext fun fn => checkFunctionFast_eq (signatureMap_getElem?_eq program) fn
    rw [hfun]
  rw [hfn]

theorem checkTables_eq_of_fields [DecidableEq α] {p q : Program α}
    (he : q.enums = p.enums) (ht : q.tables = p.tables) (hm : q.maps = p.maps) :
    checkTables q = checkTables p := by
  have hrow : checkTableRow q = checkTableRow p := by
    funext t e; unfold checkTableRow; rw [he]
  have htab : checkTable q = checkTable p := by
    funext t; unfold checkTable; rw [he, hrow]
  have hmap : checkMap q = checkMap p := by
    funext m; unfold checkMap Program.findTable?; rw [he, ht]
  unfold checkTables
  rw [ht, hm, htab, hmap]

theorem typecheck_of_same_tables [DecidableEq α] {p q : Program α}
    (hp : typecheck p = .ok ())
    (he : q.enums = p.enums) (ht : q.tables = p.tables) (hm : q.maps = p.maps)
    (hdup : findDuplicate (q.functions.map (·.name) ++ q.maps.map (·.name)) [] = none)
    (hfns : parFor (checkFunctionFast q (signatureMap q)) q.functions = .ok ()) :
    typecheck q = .ok () := by
  have hdecl : (checkDeclarations p.enums).mapError CheckError.invalidDeclarations = .ok () := by
    unfold typecheck at hp
    cases h1 : (checkDeclarations p.enums).mapError CheckError.invalidDeclarations with
    | error e => simp [h1, bind, Except.bind] at hp
    | ok u => cases u; rfl
  have htabs : checkTables p = .ok () := by
    unfold typecheck at hp
    rw [hdecl] at hp
    simp only [bind, Except.bind] at hp
    cases h2 : findDuplicate (p.functions.map (·.name) ++ p.maps.map (·.name)) [] with
    | some _ => simp [h2, throw, throwThe, MonadExceptOf.throw] at hp
    | none =>
        simp only [h2, pure, Except.pure] at hp
        cases h3 : checkTables p with
        | error e => simp [h3] at hp
        | ok u => cases u; rfl
  have hfns' : (do for fn in q.functions do checkFunction q fn : Except CheckError Unit) = .ok () := by
    rw [parFor_eq] at hfns
    have hfun : checkFunctionFast q (signatureMap q) = checkFunction q :=
      funext fun fn => checkFunctionFast_eq (signatureMap_getElem?_eq q) fn
    rw [hfun] at hfns
    exact hfns
  unfold typecheck
  rw [he, hdecl, hdup]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [checkTables_eq_of_fields he ht hm, htabs]
  exact hfns'

end Aiur
