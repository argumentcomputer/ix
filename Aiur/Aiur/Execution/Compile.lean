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
    | .literal constant =>
        unless value.type == .field do throw "literal pattern on non-field"
        return ([(← scalar value, constant)], [])
    | .tuple items =>
        let .tuple types := value.type | throw "tuple pattern on non-tuple"
        patterns decls items (← split decls types value.words)
    | .construct name ctor args =>
        unless value.type == .enum name do
          throw s!"constructor pattern for enum {name} on mismatched type"
        let some decl := decls.findEnum? name | throw s!"unknown enum {name}"
        let some constructor := decls.findConstructor? name ctor | throw s!"unknown constructor {ctor}"
        let some ctorIdx := decl.constructors.findIdx? (·.name == ctor)
          | throw s!"unknown constructor {ctor}"
        let layout ← (decls.layout (.tuple constructor.fields)).mapError reprStr
        let tagged := decl.constructors.length > 1
        let tests ← if tagged then
          let tagReg ← need value.words.head? s!"empty enum value for {name}.{ctor}"
          pure [(tagReg, (ctorIdx : F))]
        else
          pure []
        let rest := value.words.drop (if tagged then 1 else 0)
        if rest.length < layout.width then
          throw s!"short enum value for {name}.{ctor}"
        let payload := rest.take layout.width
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
    | .literal constant =>
        unless value.type == .field do throw "literal pattern on non-field"
        return ([(← scalar value, constant)], [])
    | .tuple items =>
        let .tuple types := value.type | throw "tuple pattern on non-tuple"
        patternsCtx ctx items (← splitCtx ctx types value.words)
    | .construct name ctor args =>
        unless value.type == .enum name do
          throw s!"constructor pattern for enum {name} on mismatched type"
        let some decl := ctx.enumMap[name]? | throw s!"unknown enum {name}"
        let some constructor := decl.constructors.find? (·.name == ctor)
          | throw s!"unknown constructor {ctor}"
        let some ctorIdx := decl.constructors.findIdx? (·.name == ctor)
          | throw s!"unknown constructor {ctor}"
        let width ← ctx.typeWidth (.tuple constructor.fields)
        let tagged := decl.constructors.length > 1
        let tests ← if tagged then
          let tagReg ← need value.words.head? s!"empty enum value for {name}.{ctor}"
          pure [(tagReg, (ctorIdx : F))]
        else
          pure []
        let rest := value.words.drop (if tagged then 1 else 0)
        if rest.length < width then
          throw s!"short enum value for {name}.{ctor}"
        let payload := rest.take width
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
        let some constructor := decl.constructors.find? (·.name == ctor)
          | throw s!"unknown constructor {ctor}"
        let some ctorIdx := decl.constructors.findIdx? (·.name == ctor)
          | throw s!"unknown constructor {ctor}"
        unless values.map WireValue.type == constructor.fields do
          throw s!"constructor argument type mismatch for {name}.{ctor}"
        let result ← freshCtx (.enum name) ctx
        let tagged := decl.constructors.length > 1
        let payload := values.flatMap (·.words)
        if tagged then
          let _ ← emit (.literal (← liftM (need result.words.head? "missing enum tag"))
            (ctorIdx : F))
        let dest := result.words.drop (if tagged then 1 else 0)
        if payload.length > dest.length then
          throw s!"constructor payload length {payload.length} exceeds destination {dest.length} for {name}.{ctor}"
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
            if output0.words.length != result.words.length then
              throw "match arm output width mismatch"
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
        unless output.type == result.type && output.words.length == result.words.length do
          throw "match arm output type or width mismatch"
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
  let maps ← program.maps.mapM fun map => do
    let input ← Compiler.need (tableNames.idxOf? map.input) s!"unknown map input table {map.input}"
    let output ← Compiler.need (tableNames.idxOf? map.output) s!"unknown map output table {map.output}"
    return ⟨map.name, map.params.map Prod.snd, map.result, input, output⟩
  let entries ← entries.mapM fun name => return (name, ← ctx.callable name)
  return ⟨functions, program.enums, tables, maps, entries⟩

/-- Executor compilation changes neither the source predicate nor the circuit
compiler. No circuit data or circuit layout is exported here. -/
def compile [NatCast F] [Zero F] [DecidableEq F] (program : Aiur.Program F)
    (entries : List String) : Except String (Bytecode F) := do
  match htc : typecheck program with
  | .error e => throw (reprStr e)
  | .ok () => compileChecked program htc entries

/-! ## Structural Well-Formedness of `compileChecked` -/

private theorem except_bind_ok_compile {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem mapM_forall₂_compile {ε α β : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) :
    List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact .nil
  | cons x rest ih =>
      rw [List.mapM_cons] at h
      obtain ⟨y, hy, hrest⟩ := except_bind_ok_compile h
      obtain ⟨ys', hys', hret⟩ := except_bind_ok_compile hrest
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      exact .cons hy (ih hys')

private theorem need_ok_iff {α : Type} {o : Option α} {msg : String} {x : α} :
    Compiler.need o msg = .ok x ↔ o = some x := by
  cases o <;> simp [Compiler.need]

private theorem idxOf?_eq_some_spec {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} {i : Nat} (h : xs.idxOf? a = some i) :
    i < xs.length ∧ xs[i]? = some a := by
  induction xs generalizing i with
  | nil => simp [List.idxOf?] at h
  | cons x rest ih =>
      simp only [List.idxOf?, List.findIdx?_cons] at h
      cases hbeq : (x == a) with
      | true =>
          simp only [hbeq, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨Nat.zero_lt_succ _, by simp [eq_of_beq hbeq]⟩
      | false =>
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨j, hj, rfl⟩ := h
          obtain ⟨hjLt, hjGet⟩ := ih hj
          exact ⟨Nat.succ_lt_succ hjLt, by simpa using hjGet⟩

private theorem mapM_task_get_eq {α β : Type} {f : α → Except String β}
    (xs : List α) :
    (xs.map fun x => Task.spawn (prio := .default) fun _ => f x).mapM (·.get) =
      xs.mapM f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, List.mapM_cons]
      have hget : (Task.spawn (prio := .default) fun _ => f x).get = f x := rfl
      rw [hget, ih]

private theorem functionCtx_meta [NatCast F] [Zero F] {ctx : Compiler.Ctx F}
    {fn : Aiur.Function F} {efn : Function F}
    (h : Compiler.functionCtx ctx fn = .ok efn) :
    efn.name = fn.name ∧ efn.params = fn.params.map Prod.snd ∧ efn.result = fn.result := by
  unfold Compiler.functionCtx at h
  obtain ⟨⟨_, st⟩, _, hret⟩ := except_bind_ok_compile h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  exact ⟨rfl, rfl, rfl⟩

private theorem forall₂_map_eq_of {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (heq : ∀ a b, R a b → g b = f a) : ys.map g = xs.map f := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [heq _ _ hab, ih]

private theorem forall₂_forall_right {α β : Type} {R : α → β → Prop} {P : β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (hP : ∀ a b, R a b → P b) : ∀ b ∈ ys, P b := by
  induction h with
  | nil => intro _ hb; cases hb
  | cons hab _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hP _ _ hab
      · exact ih b hb'

private theorem forall₂_exists_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    {a : α} (ha : a ∈ xs) : ∃ b ∈ ys, R a b := by
  induction h with
  | nil => cases ha
  | @cons x y xs ys hxy _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨y, List.mem_cons_self, hxy⟩
      · obtain ⟨b, hb, hrb⟩ := ih ha'
        exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

mutual
  /-- Every encoded table row produced by `Layout.encode` has exact length `layout.width`. -/
  private theorem layout_encode_length [NatCast F] [Zero F] :
      ∀ (layout : Layout) (val : Value F) (words : List F),
        layout.encode val = some words → words.length = layout.width
    | .field, .field _, _, h => by simp [Layout.encode] at h; subst h; simp [Layout.width]
    | .field, .ptr .., _, h | .field, .tuple .., _, h | .field, .construct .., _, h => by
        simp [Layout.encode] at h
    | .ptr target, .ptr actual addr, _, h => by
        simp only [Layout.encode] at h
        split at h
        · simp at h; subst h; simp [Layout.width]
        · cases h
    | .ptr _, .field _, _, h | .ptr _, .tuple _, _, h | .ptr _, .construct .., _, h => by
        simp [Layout.encode] at h
    | .tuple layouts, .tuple vals, words, h => by
        simp only [Layout.encode] at h
        rw [layout_encodeList_length layouts vals words h]
        simp [Layout.width]
    | .tuple _, .field _, _, h | .tuple _, .ptr .., _, h | .tuple _, .construct .., _, h => by
        simp [Layout.encode] at h
    | .enum name ctors, .construct actual ctor args, words, h => by
        simp only [Layout.encode] at h
        split at h
        · cases h
        · cases hctor : Layout.encodeConstructor ctors ctor args 0 with
          | none => simp [hctor, bind, Option.bind] at h
          | some pair =>
              rcases pair with ⟨idx, payload⟩
              simp only [hctor, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              have hle := layout_encodeConstructor_length_le ctors ctor args 0 idx payload hctor
              simp only [Layout.payloadWidth] at hle
              simp only [Layout.enumWords_length, List.length_append, List.length_replicate,
                Layout.width, Layout.payloadWidth]
              omega
    | .enum .., .field _, _, h | .enum .., .ptr .., _, h | .enum .., .tuple .., _, h => by
        simp [Layout.encode] at h
  termination_by layout => sizeOf layout

  private theorem layout_encodeList_length [NatCast F] [Zero F] :
      ∀ (layouts : List Layout) (vals : List (Value F)) (words : List F),
        Layout.encodeList layouts vals = some words →
        words.length = (layouts.map Layout.width).sum
    | [], [], words, h => by simp [Layout.encodeList] at h; subst h; rfl
    | [], _ :: _, _, h => by simp [Layout.encodeList] at h
    | _ :: _, [], _, h => by simp [Layout.encodeList] at h
    | l :: ls, v :: vs, words, h => by
        simp only [Layout.encodeList] at h
        cases hw : l.encode v with
        | none => simp [hw, bind, Option.bind] at h
        | some w =>
            simp only [hw, bind, Option.bind] at h
            cases hws : Layout.encodeList ls vs with
            | none => simp [hws] at h
            | some ws =>
                simp only [hws, pure, Option.some.injEq] at h
                subst h
                rw [List.length_append, layout_encode_length l v w hw,
                  layout_encodeList_length ls vs ws hws, List.map_cons, List.sum_cons]
  termination_by layouts => sizeOf layouts

  private theorem layout_encodeConstructor_length_le [NatCast F] [Zero F] :
      ∀ (ctors : List (String × Layout)) (ctor : String) (args : List (Value F))
        (idx outIdx : Nat) (payload : List F),
        Layout.encodeConstructor ctors ctor args idx = some (outIdx, payload) →
        payload.length ≤ Layout.payloadWidth ctors
    | [], _, _, _, _, _, h => by simp [Layout.encodeConstructor] at h
    | (nm, l) :: rest, ctor, args, idx, outIdx, payload, h => by
        simp only [Layout.encodeConstructor] at h
        split at h
        · cases hw : l.encode (.tuple args) with
          | none => simp [hw, bind, Option.bind] at h
          | some w =>
              simp only [hw, bind, Option.bind, pure, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              rw [layout_encode_length l (.tuple args) w hw]
              exact Nat.le_max_left l.width (Layout.payloadWidth rest)
        · exact (layout_encodeConstructor_length_le rest ctor args (idx + 1) outIdx payload h).trans
            (Nat.le_max_right l.width (Layout.payloadWidth rest))
  termination_by ctors => sizeOf ctors
end

/-- **Structural Well-Formedness of `Execution.compileChecked`:**
Whenever `compileChecked program htc entries = .ok bc`, the emitted `Bytecode` satisfies:
1. `bc.enums = program.enums`;
2. `bc.functions`, `bc.tables`, `bc.maps`, and callable names (`functions ++ maps`) match
   `program`'s declarations in exact order;
3. Every emitted fixed map's `input` and `output` table indices are strictly in-bounds
   (`< bc.tables.length`) and point to the exact named input/output tables in `bc.tables`;
4. Every emitted table row's length matches the declared layout width of `table.type` under
   `bc.enums`;
5. `bc.entries.map Prod.fst = entries`. -/
theorem compileChecked_wellFormed [NatCast F] [Zero F] [DecidableEq F]
    {program : Aiur.Program F} {htc : typecheck program = .ok ()}
    {entries : List String} {bc : Bytecode F}
    (h : compileChecked program htc entries = .ok bc) :
    bc.enums = program.enums ∧
    bc.functions.map (·.name) = program.functions.map (·.name) ∧
    bc.tables.map (·.name) = program.tables.map (·.name) ∧
    bc.tables.map (·.type) = program.tables.map (·.rowType) ∧
    bc.maps.map (·.name) = program.maps.map (·.name) ∧
    bc.functions.map (·.name) ++ bc.maps.map (·.name) =
      program.functions.map (·.name) ++ program.maps.map (·.name) ∧
    bc.entries.map Prod.fst = entries ∧
    (∀ m ∈ bc.maps, m.input < bc.tables.length ∧ m.output < bc.tables.length) ∧
    List.Forall₂ (fun pm bm =>
      bm.name = pm.name ∧
      bm.params = pm.params.map Prod.snd ∧
      bm.result = pm.result ∧
      bm.input < bc.tables.length ∧
      bm.output < bc.tables.length ∧
      (bc.tables[bm.input]?).map (·.name) = some pm.input ∧
      (bc.tables[bm.output]?).map (·.name) = some pm.output) program.maps bc.maps ∧
    (∀ t ∈ bc.tables, ∃ layout, bc.enums.layout t.type = .ok layout ∧
      ∀ r ∈ t.rows, r.length = layout.width) := by
  unfold compileChecked at h
  dsimp only at h
  split at h
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [pure_bind] at h
    obtain ⟨_, _, h⟩ := except_bind_ok_compile h
    rw [mapM_task_get_eq, mapM_task_get_eq] at h
    obtain ⟨functions, hfns, h⟩ := except_bind_ok_compile h
    obtain ⟨tables, htbls, h⟩ := except_bind_ok_compile h
    obtain ⟨maps, hmaps, h⟩ := except_bind_ok_compile h
    obtain ⟨ents, hents, hret⟩ := except_bind_ok_compile h
    simp only [pure, Except.pure, Except.ok.injEq] at hret
    subst hret
    have hfnFor := mapM_forall₂_compile hfns
    have htblFor := mapM_forall₂_compile htbls
    have hmapFor := mapM_forall₂_compile hmaps
    have hentFor := mapM_forall₂_compile hents
    have hfnNames : functions.map (·.name) = program.functions.map (·.name) :=
      forall₂_map_eq_of hfnFor fun _ _ hs => (functionCtx_meta hs).1
    have htblStep : ∀ (pt : Aiur.Table F) (et : Table F),
        (do
          let layout ← (program.enums.layout pt.rowType).mapError reprStr
          let rows ← pt.rows.mapM fun (row : Constant F) =>
            Compiler.need (layout.encode row.toValue) s!"cannot encode table {pt.name}"
          pure (⟨pt.name, pt.rowType, rows⟩ : Table F)) = .ok et →
        et.name = pt.name ∧ et.type = pt.rowType ∧
        ∃ layout, program.enums.layout et.type = .ok layout ∧
          ∀ r ∈ et.rows, r.length = layout.width := by
      intro pt et hstep
      obtain ⟨layout, hlay, hrest⟩ := except_bind_ok_compile hstep
      obtain ⟨rows, hrows, hret⟩ := except_bind_ok_compile hrest
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      have hlayOk : program.enums.layout pt.rowType = .ok layout := by
        cases hlo : program.enums.layout pt.rowType with
        | error _ => simp [hlo, Except.mapError] at hlay
        | ok l => simp [hlo, Except.mapError] at hlay; subst hlay; rfl
      have hrowFor := mapM_forall₂_compile hrows
      have hrowLens : ∀ r ∈ rows, r.length = layout.width :=
        forall₂_forall_right hrowFor fun sr er hsr =>
          layout_encode_length layout sr.toValue er (need_ok_iff.mp hsr)
      exact ⟨rfl, rfl, layout, hlayOk, hrowLens⟩
    have htblNames : tables.map (·.name) = program.tables.map (·.name) :=
      forall₂_map_eq_of htblFor fun pt et hs => (htblStep pt et hs).1
    have htblTypes : tables.map (·.type) = program.tables.map (·.rowType) :=
      forall₂_map_eq_of htblFor fun pt et hs => (htblStep pt et hs).2.1
    have htblRows : ∀ t ∈ tables, ∃ layout, program.enums.layout t.type = .ok layout ∧
        ∀ r ∈ t.rows, r.length = layout.width :=
      forall₂_forall_right htblFor fun pt et hs => (htblStep pt et hs).2.2
    have htblLen : tables.length = (program.tables.map (·.name)).length := by
      rw [← htblNames, List.length_map]
    have hmapSpec :
        List.Forall₂ (fun pm bm =>
          bm.name = pm.name ∧
          bm.params = pm.params.map Prod.snd ∧
          bm.result = pm.result ∧
          bm.input < tables.length ∧
          bm.output < tables.length ∧
          (tables[bm.input]?).map (·.name) = some pm.input ∧
          (tables[bm.output]?).map (·.name) = some pm.output) program.maps maps := by
      refine hmapFor.imp fun {pm bm} hstep => ?_
      obtain ⟨inp, hinp, hrest⟩ := except_bind_ok_compile hstep
      obtain ⟨out, hout, hret⟩ := except_bind_ok_compile hrest
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      obtain ⟨hinLt, hinGet⟩ := idxOf?_eq_some_spec (need_ok_iff.mp hinp)
      obtain ⟨houtLt, houtGet⟩ := idxOf?_eq_some_spec (need_ok_iff.mp hout)
      have hinT : (tables[inp]?).map (·.name) = some pm.input := by
        rw [← List.getElem?_map, htblNames]; exact hinGet
      have houtT : (tables[out]?).map (·.name) = some pm.output := by
        rw [← List.getElem?_map, htblNames]; exact houtGet
      exact ⟨rfl, rfl, rfl, htblLen ▸ hinLt, htblLen ▸ houtLt, hinT, houtT⟩
    have hmapNames : maps.map (·.name) = program.maps.map (·.name) :=
      forall₂_map_eq_of hmapSpec fun _ _ hs => hs.1
    have hmapBounds : ∀ m ∈ maps, m.input < tables.length ∧ m.output < tables.length :=
      forall₂_forall_right hmapSpec fun _ _ hs => ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩
    have hentNames : ents.map Prod.fst = entries := by
      have := forall₂_map_eq_of hentFor (f := id) (g := Prod.fst) fun nm ent hstep => by
        obtain ⟨idx, _, hret⟩ := except_bind_ok_compile hstep
        simp only [pure, Except.pure, Except.ok.injEq] at hret
        subst hret
        rfl
      simpa using this
    exact ⟨rfl, hfnNames, htblNames, htblTypes, hmapNames,
      by rw [hfnNames, hmapNames], hentNames, hmapBounds, hmapSpec, htblRows⟩

/-- Negative control: `compileChecked` fails closed (never returns `.ok`) if any fixed map
references an input or output table name absent from `program.tables`. -/
theorem compileChecked_rejects_missing_map_table [NatCast F] [Zero F] [DecidableEq F]
    {program : Aiur.Program F} {htc : typecheck program = .ok ()}
    {entries : List String} {pm : MapDecl} (hmem : pm ∈ program.maps)
    (hmiss : pm.input ∉ program.tables.map (·.name) ∨ pm.output ∉ program.tables.map (·.name)) :
    (compileChecked program htc entries).isOk = false := by
  cases hc : compileChecked program htc entries with
  | error _ => rfl
  | ok bc =>
      exfalso
      obtain ⟨_, _, htblNames, _, _, _, _, _, hmapSpec, _⟩ := compileChecked_wellFormed hc
      obtain ⟨bm, _, hspec⟩ := forall₂_exists_right hmapSpec hmem
      rcases hmiss with hmissIn | hmissOut
      · have hin := hspec.2.2.2.2.2.1
        rw [← List.getElem?_map, htblNames] at hin
        exact hmissIn (List.mem_of_getElem? hin)
      · have hout := hspec.2.2.2.2.2.2
        rw [← List.getElem?_map, htblNames] at hout
        exact hmissOut (List.mem_of_getElem? hout)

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

/-- Structural well-formedness of `Prepared.compileExecutionFromInlined`: fixed-map table
indices are in-bounds `< bc.tables.length`, and `tables`/`maps`/callable names match `inlined`. -/
theorem Prepared.compileExecutionFromInlined_wellFormed [NatCast F] [Zero F] [DecidableEq F]
    {program : Program F} {prepared : Prepared program}
    {inlined : Aiur.Program F} {htc : typecheck inlined = .ok ()}
    {bc : Execution.Bytecode F}
    (h : prepared.compileExecutionFromInlined inlined htc = .ok bc) :
    bc.enums = inlined.enums ∧
    bc.functions.map (·.name) = inlined.functions.map (·.name) ∧
    bc.tables.map (·.name) = inlined.tables.map (·.name) ∧
    bc.maps.map (·.name) = inlined.maps.map (·.name) ∧
    bc.functions.map (·.name) ++ bc.maps.map (·.name) =
      inlined.functions.map (·.name) ++ inlined.maps.map (·.name) ∧
    (∀ m ∈ bc.maps, m.input < bc.tables.length ∧ m.output < bc.tables.length) ∧
    (∀ t ∈ bc.tables, ∃ layout, bc.enums.layout t.type = .ok layout ∧
      ∀ r ∈ t.rows, r.length = layout.width) := by
  unfold Prepared.compileExecutionFromInlined at h
  cases hcode : Execution.compileChecked inlined htc prepared.entries with
  | error _ => simp [hcode, bind, Except.bind] at h
  | ok code =>
      simp only [hcode, bind, Except.bind] at h
      split at h
      · cases h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨h1, h2, h3, _, h5, h6, _, h8, _, h10⟩ :=
          Execution.compileChecked_wellFormed hcode
        exact ⟨h1, h2, h3, h5, h6, h8, h10⟩

/-- info: 'Aiur.Execution.compileChecked_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Execution.compileChecked_wellFormed

/-- info: 'Aiur.Execution.compileChecked_rejects_missing_map_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Execution.compileChecked_rejects_missing_map_table

/-- info: 'Aiur.Modules.Prepared.compileExecutionFromInlined_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Modules.Prepared.compileExecutionFromInlined_wellFormed

end Aiur.Modules
