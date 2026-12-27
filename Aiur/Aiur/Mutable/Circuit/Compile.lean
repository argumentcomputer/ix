import Aiur.Mutable.Circuit.Basic
import Aiur.Mutable.Typecheck

set_option backward.do.legacy false

/-! # Certified Circuit Compiler for Mutable Aiur (`Aiur.Mutable.Circuit.Compile`)

Compiles a typechecked `MutProgram F` into a `MutSystem F`:
- Global `noMemoize` is propagated to `MutSystem.noMemoize`.
- Pure functions (`isMutable = false`) compile with `tIn = none`, `tOut = none`,
  `ramOps = []`, `tsChecks = []`, `sliceInits = []`, `events = []`, and pure calls
  (`timing = none`), while still permitting `.sliceLen` and `.sliceSub` (with 48-bit
  `<RANGE16>` `rangeChecks`).
- Mutable functions (`isMutable = true`) allocate `tIn`, perform a mandatory `+1`
  entry timestamp bump, thread `curTs : ArithExpr F` through every expression in
  exact source evaluation order, record chronological `MutEvent`s (RAM ops, mutable calls,
  and `<SLICE_INIT:w>` bulk slice allocations), emit 48-bit 3-limb `TsRangeCheck`s on
  `read`/`write`/`sliceRead`/`sliceWrite` and 48-bit `Range48Check`s on slice bounds,
  and constrain join timestamps across `matchValue` arms.
-/

namespace Aiur.Mutable.Circuit

inductive MutCompileError where
  | invalidProgram (error : MutCheckError)
  | duplicatePattern (function : String)
  | tagCollision (enumName : String)
  | invalidShape
  deriving Repr, BEq

namespace Compiler

/-- Monotonically growing compiler state; events are returned structurally in `Lowered`
so `BuildState` only ever appends. -/
structure BuildState (F : Type) where
  nextVar : Nat := 0
  constraints : Array (Constraint F) := #[]
  sends : Array (MutSend F) := #[]
  memory : Array (MutMemoryLookup F) := #[]
  ramOps : Array (RamOp F) := #[]
  tsChecks : Array (TsRangeCheck F) := #[]
  rangeChecks : Array (Range48Check F) := #[]
  sliceInits : Array (SliceInitOp F) := #[]

abbrev Build (F : Type) := StateT (BuildState F) (Except MutCompileError)
abbrev Symbolic (F : Type) := MutWireValue (ArithExpr F)
abbrev Locals (F : Type) := List (String × Symbolic F)

/-- Result of lowering a single expression: symbolic output value, updated timestamp
expression, and chronologically ordered mutable events. -/
structure Lowered (F : Type) where
  value : Symbolic F
  nextTs : ArithExpr F
  events : List (MutEvent F)

/-- 3-limb 48-bit timestamp difference polynomial:
`curTs - prevTs - 1 - (l0 + 2^16 * l1 + 2^32 * l2)`. -/
def tsDiffPoly [Field F] (curTs prevTs : ArithExpr F) (l0 l1 l2 : Var) : ArithExpr F :=
  .sub (.sub (.sub curTs prevTs) (.const 1))
    (.add (.add (.var l0) (.mul (.const ((2 ^ 16 : Nat) : F)) (.var l1)))
      (.mul (.const ((2 ^ 32 : Nat) : F)) (.var l2)))

/-- 3-limb 48-bit range-check polynomial:
`val - (l0 + 2^16 * l1 + 2^32 * l2)`. -/
def range48Poly [Field F] (val : ArithExpr F) (l0 l1 l2 : Var) : ArithExpr F :=
  .sub val
    (.add (.add (.var l0) (.mul (.const ((2 ^ 16 : Nat) : F)) (.var l1)))
      (.mul (.const ((2 ^ 32 : Nat) : F)) (.var l2)))

def fresh : Build F Var := do
  let state ← get
  set { state with nextVar := state.nextVar + 1 }
  return state.nextVar

def constrain (polynomial : ArithExpr F) : Build F Unit :=
  modify fun state => { state with constraints := state.constraints.push polynomial }

def guarded (enable polynomial : ArithExpr F) : Build F Unit :=
  constrain (.mul enable polynomial)

def boolean [Field F] (selector : ArithExpr F) : Build F Unit :=
  constrain (.mul selector (.sub selector (.const 1)))

def requireCell (enable address : ArithExpr F) (value : Symbolic F) : Build F Unit :=
  modify fun state => { state with memory := state.memory.push ⟨address, value, enable⟩ }

def emitRamOp (op : RamOp F) : Build F Unit :=
  modify fun state => { state with ramOps := state.ramOps.push op }

def emitTsCheck (chk : TsRangeCheck F) : Build F Unit :=
  modify fun state => { state with tsChecks := state.tsChecks.push chk }

def emitRangeCheck (chk : Range48Check F) : Build F Unit :=
  modify fun state => { state with rangeChecks := state.rangeChecks.push chk }

def emitSliceInit (op : SliceInitOp F) : Build F Unit :=
  modify fun state => { state with sliceInits := state.sliceInits.push op }

def emitSend (send : MutSend F) : Build F Unit :=
  modify fun state => { state with sends := state.sends.push send }

/-- Emit a 48-bit 3×16-bit `<RANGE16>` check on `val` under `enable`. -/
def emitRange48 [Field F] (enable val : ArithExpr F) : Build F Unit := do
  let l0 ← fresh
  let l1 ← fresh
  let l2 ← fresh
  boolean enable
  guarded enable (range48Poly val l0 l1 l2)
  emitRangeCheck ⟨val, [l0, l1, l2], enable⟩

def getLayout (decls : MutDeclarations) (type : MutTy) : Build F MutLayout :=
  liftM ((decls.layout type).mapError
    (MutCompileError.invalidProgram ∘ MutCheckError.invalidDeclarations))

def freshWords (count : Nat) : Build F (List Var) := do
  let state ← get
  set { state with nextVar := state.nextVar + count }
  return List.range' state.nextVar count

/-- Allocate fresh variables for every flat column of `type`. -/
def freshValue (decls : MutDeclarations) (type : MutTy) : Build F (MutWireValue Var) := do
  let layout ← getLayout decls type
  return ⟨type, ← freshWords layout.width⟩

def freshValues (decls : MutDeclarations) (types : List MutTy) :
    Build F (List (MutWireValue Var)) :=
  types.mapM (freshValue decls)

/-- Statically slice flat tuple/payload words according to `types`. -/
def splitValues (decls : MutDeclarations) : List MutTy → List α → Build F (List (MutWireValue α))
  | [], [] => pure []
  | type :: types, words => do
      let layout ← getLayout decls type
      if words.length < layout.width then throw .invalidShape
      return ⟨type, words.take layout.width⟩ ::
        (← splitValues decls types (words.drop layout.width))
  | [], _ :: _ => throw .invalidShape

/-- Exact zero-equality indicator over any field `F`. -/
def equalIndicator [Field F] (difference : ArithExpr F) : Build F (ArithExpr F) := do
  let equal := ArithExpr.var (← fresh)
  let inverse := ArithExpr.var (← fresh)
  boolean equal
  constrain (.mul difference equal)
  constrain (.sub (.mul difference inverse) (.sub (.const 1) equal))
  return equal

def zeroWords (enable : ArithExpr F) : List (ArithExpr F) → Build F Unit
  | [] => pure ()
  | word :: words => do
      guarded enable word
      zeroWords enable words

mutual
  /-- Validate canonical enum tags and zero padding under `enable`. -/
  def validate [Field F] : MutLayout → ArithExpr F → List (ArithExpr F) → Build F Unit
    | .field, _, [_] | .ptr _, _, [_] | .mutPtr _, _, [_] | .mutSlice _, _, [_, _] => pure ()
    | .tuple layouts, enable, words => validateList layouts enable words
    | .enum _ constructors, enable, words => do
        let some (tag, payload) := MutLayout.enumParts constructors.length (.const 0) words
          | throw .invalidShape
        if payload.length != MutLayout.payloadWidth constructors then throw .invalidShape
        let tests ← validateConstructors constructors enable tag payload 0
        guarded enable (.sub (tests.foldl ArithExpr.add (.const 0)) (.const 1))
    | _, _, _ => throw .invalidShape
  termination_by layout _ _ => sizeOf layout

  def validateList [Field F] : List MutLayout → ArithExpr F → List (ArithExpr F) → Build F Unit
    | [], _, [] => pure ()
    | layout :: layouts, enable, words => do
        if words.length < layout.width then throw .invalidShape
        validate layout enable (words.take layout.width)
        validateList layouts enable (words.drop layout.width)
    | [], _, _ :: _ => throw .invalidShape
  termination_by layouts _ _ => sizeOf layouts

  def validateConstructors [Field F] : List (String × MutLayout) → ArithExpr F → ArithExpr F →
      List (ArithExpr F) → Nat → Build F (List (ArithExpr F))
    | [], _, _, _, _ => pure []
    | (_, layout) :: constructors, enable, tag, payload, index => do
        let test ← equalIndicator (.sub tag (.const (index : F)))
        let selected := ArithExpr.mul enable test
        validate layout selected (payload.take layout.width)
        zeroWords selected (payload.drop layout.width)
        return test :: (← validateConstructors constructors enable tag payload (index + 1))
  termination_by constructors _ _ _ _ => sizeOf constructors
end

def validateValue [Field F] (decls : MutDeclarations) (enable : ArithExpr F) (value : Symbolic F) :
    Build F Unit := do
  validate (← getLayout decls value.type) enable value.words

def validateValues [Field F] (decls : MutDeclarations) (enable : ArithExpr F) :
    List (Symbolic F) → Build F Unit
  | [] => pure ()
  | value :: values => do
      validateValue decls enable value
      validateValues decls enable values

def checkPatterns [DecidableEq F] (decls : MutDeclarations) (function : String) :
    List (MutPattern F × MutExpr F) → List (MutPattern F) → Except MutCompileError Unit
  | [], _ => pure ()
  | (pattern, _) :: rest, seen => do
      if seen.any (fun other => decide (pattern.condition = other)) then
        throw (.duplicatePattern function)
      if pattern.irrefutable decls then return ()
      checkPatterns decls function rest (pattern.condition :: seen)

mutual
  def lowerPattern [Field F] (decls : MutDeclarations) (pattern : MutPattern F)
      (value : Symbolic F) : Build F (ArithExpr F × Locals F) := do
    match pattern with
    | .wildcard => return (.const 1, [])
    | .bind name => return (.const 1, [(name, value)])
    | .literal literal =>
        let ⟨.field, [word]⟩ := value | throw .invalidShape
        return (← equalIndicator (.sub word (.const literal)), [])
    | .tuple patterns =>
        let .tuple types := value.type | throw .invalidShape
        lowerPatterns decls patterns (← splitValues decls types value.words)
    | .construct name ctor patterns =>
        if value.type ≠ .enum name then throw .invalidShape
        let some definition := decls.findEnum? name | throw .invalidShape
        let index := definition.constructors.findIdx (·.name == ctor)
        let some constructor := definition.constructors[index]? | throw .invalidShape
        let some (tag, payload) :=
          MutLayout.enumParts definition.constructors.length (.const 0) value.words
          | throw .invalidShape
        let layout ← getLayout decls (.tuple constructor.fields)
        let values ← splitValues decls constructor.fields (payload.take layout.width)
        let tagTest ← equalIndicator (.sub tag (.const (index : F)))
        let (payloadTest, bindings) ← lowerPatterns decls patterns values
        return (.mul tagTest payloadTest, bindings)
  termination_by sizeOf pattern

  def lowerPatterns [Field F] (decls : MutDeclarations) (patterns : List (MutPattern F))
      (values : List (Symbolic F)) : Build F (ArithExpr F × Locals F) := do
    match patterns, values with
    | [], [] => return (.const 1, [])
    | pattern :: patterns, value :: values =>
        let (test, bindings) ← lowerPattern decls pattern value
        let (tests, rest) ← lowerPatterns decls patterns values
        return (.mul test tests, bindings ++ rest)
    | _, _ => throw .invalidShape
  termination_by sizeOf patterns
end

def constrainWords (enable : ArithExpr F) :
    List (ArithExpr F) → List (ArithExpr F) → Build F Unit
  | [], [] => pure ()
  | x :: xs, y :: ys => do
      guarded enable (.sub x y)
      constrainWords enable xs ys
  | _, _ => throw .invalidShape

def constrainValue (enable : ArithExpr F) (left right : Symbolic F) : Build F Unit := do
  if left.type ≠ right.type then throw .invalidShape
  constrainWords enable left.words right.words

def asField : Symbolic F → Build F (ArithExpr F)
  | ⟨.field, [word]⟩ => pure word
  | _ => throw .invalidShape

def excludePairs (selectors : List (ArithExpr F)) : Build F Unit := do
  match selectors with
  | [] => return ()
  | selector :: rest =>
      for other in rest do constrain (.mul selector other)
      excludePairs rest

mutual
  /-- Lower an expression in exact source evaluation order, threading the logical timestamp
  `curTs` and recording chronological mutable events. -/
  def lowerExpr [Field F] [DecidableEq F] (program : MutProgram F) (function : String)
      (isMutable : Bool) (locals : Locals F) (enable : ArithExpr F) (curTs : ArithExpr F)
      (expr : MutExpr F) : Build F (Lowered F) := do
    match expr with
    | .literal value => return ⟨.field (.const value), curTs, []⟩
    | .var name =>
        let some (_, value) := locals.find? (·.1 == name)
          | throw (.invalidProgram (.unboundVariable function name))
        return ⟨value, curTs, []⟩
    | .tuple items =>
        let (values, ts', evs) ← lowerArgs program function isMutable locals enable curTs items
        return ⟨.tuple values, ts', evs⟩
    | .construct name ctor args =>
        let some definition := program.enums.findEnum? name | throw .invalidShape
        let index := definition.constructors.findIdx (·.name == ctor)
        let some constructor := definition.constructors[index]? | throw .invalidShape
        let (values, ts', evs) ← lowerArgs program function isMutable locals enable curTs args
        if values.map MutWireValue.type ≠ constructor.fields then throw .invalidShape
        let layout ← getLayout program.enums (.enum name)
        let payload := values.flatMap MutWireValue.words
        let tagWidth := MutLayout.tagWidth definition.constructors.length
        if payload.length + tagWidth > layout.width then throw .invalidShape
        let wire : Symbolic F :=
          ⟨.enum name, MutLayout.enumWords definition.constructors.length (.const (index : F))
            (payload ++ List.replicate (layout.width - tagWidth - payload.length) (.const 0))⟩
        return ⟨wire, ts', evs⟩
    | .project value index =>
        let res ← lowerExpr program function isMutable locals enable curTs value
        let .tuple types := res.value.type | throw .invalidShape
        let items ← splitValues program.enums types res.value.words
        let some projected := items[index]? | throw .invalidShape
        return ⟨projected, res.nextTs, res.events⟩
    | .letValue pattern value body =>
        let vRes ← lowerExpr program function isMutable locals enable curTs value
        let (test, bindings) ← lowerPattern program.enums pattern vRes.value
        guarded enable (.sub test (.const 1))
        let bRes ← lowerExpr program function isMutable (bindings ++ locals) enable vRes.nextTs body
        return ⟨bRes.value, bRes.nextTs, vRes.events ++ bRes.events⟩
    | .store operand =>
        let vRes ← lowerExpr program function isMutable locals enable curTs operand
        let address ← fresh
        boolean enable
        validateValue program.enums enable vRes.value
        requireCell enable (.var address) vRes.value
        return ⟨.ptr vRes.value.type (.var address), vRes.nextTs, vRes.events⟩
    | .load operand =>
        let pRes ← lowerExpr program function isMutable locals enable curTs operand
        let ⟨.ptr target, [address]⟩ := pRes.value | throw .invalidShape
        let result ← freshValue program.enums target
        let value := result.map ArithExpr.var
        boolean enable
        validateValue program.enums enable value
        requireCell enable address value
        return ⟨value, pRes.nextTs, pRes.events⟩
    | .alloc operand =>
        if !isMutable then throw .invalidShape
        let vRes ← lowerExpr program function isMutable locals enable curTs operand
        let address ← fresh
        boolean enable
        validateValue program.enums enable vRes.value
        let op : RamOp F := {
          kind := .alloc
          width := vRes.value.words.length
          address := .var address
          prevTs := .const 0
          curTs := vRes.nextTs
          oldValue := ⟨vRes.value.type, []⟩
          newValue := vRes.value
          enable := enable
        }
        emitRamOp op
        return ⟨.mutPtr vRes.value.type (.var address), .add vRes.nextTs (.const 1),
          vRes.events ++ [.ram op]⟩
    | .read operand =>
        if !isMutable then throw .invalidShape
        let pRes ← lowerExpr program function isMutable locals enable curTs operand
        let ⟨.mutPtr target, [address]⟩ := pRes.value | throw .invalidShape
        let val ← freshValue program.enums target
        let valSym := val.map ArithExpr.var
        let tPrev ← fresh
        let l0 ← fresh
        let l1 ← fresh
        let l2 ← fresh
        boolean enable
        validateValue program.enums enable valSym
        guarded enable (tsDiffPoly pRes.nextTs (.var tPrev) l0 l1 l2)
        emitTsCheck ⟨pRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩
        let op : RamOp F := {
          kind := .read
          width := val.words.length
          address := address
          prevTs := .var tPrev
          curTs := pRes.nextTs
          oldValue := valSym
          newValue := valSym
          enable := enable
        }
        emitRamOp op
        return ⟨valSym, .add pRes.nextTs (.const 1), pRes.events ++ [.ram op]⟩
    | .write ptrExpr valExpr =>
        if !isMutable then throw .invalidShape
        let pRes ← lowerExpr program function isMutable locals enable curTs ptrExpr
        let ⟨.mutPtr target, [address]⟩ := pRes.value | throw .invalidShape
        let vRes ← lowerExpr program function isMutable locals enable pRes.nextTs valExpr
        if vRes.value.type ≠ target then throw .invalidShape
        let oldVal ← freshValue program.enums target
        let oldValSym := oldVal.map ArithExpr.var
        let tPrev ← fresh
        let l0 ← fresh
        let l1 ← fresh
        let l2 ← fresh
        boolean enable
        validateValue program.enums enable vRes.value
        guarded enable (tsDiffPoly vRes.nextTs (.var tPrev) l0 l1 l2)
        emitTsCheck ⟨vRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩
        let op : RamOp F := {
          kind := .write
          width := vRes.value.words.length
          address := address
          prevTs := .var tPrev
          curTs := vRes.nextTs
          oldValue := oldValSym
          newValue := vRes.value
          enable := enable
        }
        emitRamOp op
        return ⟨.tuple [], .add vRes.nextTs (.const 1), pRes.events ++ vRes.events ++ [.ram op]⟩
    | .allocSlice initExpr lenExpr =>
        if !isMutable then throw .invalidShape
        let iRes ← lowerExpr program function isMutable locals enable curTs initExpr
        let lRes ← lowerExpr program function isMutable locals enable iRes.nextTs lenExpr
        let lenField ← asField lRes.value
        let isZeroVar ← fresh
        let nonEmptyVar ← fresh
        let invLenVar ← fresh
        let baseVar ← fresh
        let tAfterVar ← fresh
        let isZero : ArithExpr F := .var isZeroVar
        let nonEmpty : ArithExpr F := .var nonEmptyVar
        let invLen : ArithExpr F := .var invLenVar
        let base : ArithExpr F := .var baseVar
        let tAfter : ArithExpr F := .var tAfterVar
        boolean enable
        validateValue program.enums enable iRes.value
        boolean isZero
        guarded enable (.mul isZero lenField)
        constrain (.sub nonEmpty (.mul enable (.sub (.const 1) isZero)))
        boolean nonEmpty
        constrain (.mul nonEmpty (.sub (.const 1) (.mul lenField invLen)))
        constrain (.mul (.sub enable nonEmpty) base)
        constrain (.mul (.sub enable nonEmpty) (.sub tAfter lRes.nextTs))
        constrain (.mul nonEmpty (.sub (.sub tAfter lRes.nextTs) lenField))
        let op : SliceInitOp F := {
          width := iRes.value.words.length
          tIn := lRes.nextTs
          len := lenField
          init := iRes.value
          base := base
          tOut := tAfter
          enable := nonEmpty
        }
        emitSliceInit op
        return ⟨.mutSlice iRes.value.type base lenField, tAfter,
          iRes.events ++ lRes.events ++ [.sliceInit op]⟩
    | .sliceLen sliceExpr =>
        let sRes ← lowerExpr program function isMutable locals enable curTs sliceExpr
        let ⟨.mutSlice _, [_, len]⟩ := sRes.value | throw .invalidShape
        return ⟨.field len, sRes.nextTs, sRes.events⟩
    | .sliceRead sliceExpr idxExpr =>
        if !isMutable then throw .invalidShape
        let sRes ← lowerExpr program function isMutable locals enable curTs sliceExpr
        let ⟨.mutSlice target, [base, len]⟩ := sRes.value | throw .invalidShape
        let iRes ← lowerExpr program function isMutable locals enable sRes.nextTs idxExpr
        let idx ← asField iRes.value
        emitRange48 enable idx
        emitRange48 enable (.sub (.sub len (.const 1)) idx)
        let val ← freshValue program.enums target
        let valSym := val.map ArithExpr.var
        let tPrev ← fresh
        let l0 ← fresh
        let l1 ← fresh
        let l2 ← fresh
        boolean enable
        validateValue program.enums enable valSym
        guarded enable (tsDiffPoly iRes.nextTs (.var tPrev) l0 l1 l2)
        emitTsCheck ⟨iRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩
        let op : RamOp F := {
          kind := .read
          width := val.words.length
          address := .add base idx
          prevTs := .var tPrev
          curTs := iRes.nextTs
          oldValue := valSym
          newValue := valSym
          enable := enable
        }
        emitRamOp op
        return ⟨valSym, .add iRes.nextTs (.const 1),
          sRes.events ++ iRes.events ++ [.ram op]⟩
    | .sliceWrite sliceExpr idxExpr valExpr =>
        if !isMutable then throw .invalidShape
        let sRes ← lowerExpr program function isMutable locals enable curTs sliceExpr
        let ⟨.mutSlice target, [base, len]⟩ := sRes.value | throw .invalidShape
        let iRes ← lowerExpr program function isMutable locals enable sRes.nextTs idxExpr
        let idx ← asField iRes.value
        let vRes ← lowerExpr program function isMutable locals enable iRes.nextTs valExpr
        if vRes.value.type ≠ target then throw .invalidShape
        emitRange48 enable idx
        emitRange48 enable (.sub (.sub len (.const 1)) idx)
        let oldVal ← freshValue program.enums target
        let oldValSym := oldVal.map ArithExpr.var
        let tPrev ← fresh
        let l0 ← fresh
        let l1 ← fresh
        let l2 ← fresh
        boolean enable
        validateValue program.enums enable vRes.value
        guarded enable (tsDiffPoly vRes.nextTs (.var tPrev) l0 l1 l2)
        emitTsCheck ⟨vRes.nextTs, .var tPrev, [l0, l1, l2], enable⟩
        let op : RamOp F := {
          kind := .write
          width := vRes.value.words.length
          address := .add base idx
          prevTs := .var tPrev
          curTs := vRes.nextTs
          oldValue := oldValSym
          newValue := vRes.value
          enable := enable
        }
        emitRamOp op
        return ⟨.tuple [], .add vRes.nextTs (.const 1),
          sRes.events ++ iRes.events ++ vRes.events ++ [.ram op]⟩
    | .sliceSub sliceExpr startExpr newLenExpr =>
        let sRes ← lowerExpr program function isMutable locals enable curTs sliceExpr
        let ⟨.mutSlice target, [base, len]⟩ := sRes.value | throw .invalidShape
        let stRes ← lowerExpr program function isMutable locals enable sRes.nextTs startExpr
        let start ← asField stRes.value
        let nlRes ← lowerExpr program function isMutable locals enable stRes.nextTs newLenExpr
        let newLen ← asField nlRes.value
        emitRange48 enable start
        emitRange48 enable newLen
        emitRange48 enable (.sub (.sub len start) newLen)
        let isZeroVar ← fresh
        let invNewVar ← fresh
        let outBaseVar ← fresh
        let isZero : ArithExpr F := .var isZeroVar
        let invNew : ArithExpr F := .var invNewVar
        let outBase : ArithExpr F := .var outBaseVar
        boolean isZero
        guarded enable (.mul isZero newLen)
        guarded enable (.mul (.sub (.const 1) isZero) (.sub (.const 1) (.mul newLen invNew)))
        guarded enable (.mul isZero outBase)
        guarded enable (.mul (.sub (.const 1) isZero) (.sub outBase (.add base start)))
        return ⟨.mutSlice target outBase newLen, nlRes.nextTs,
          sRes.events ++ stRes.events ++ nlRes.events⟩
    | .neg value =>
        let vRes ← lowerExpr program function isMutable locals enable curTs value
        let poly ← asField vRes.value
        return ⟨.field (.sub (.const 0) poly), vRes.nextTs, vRes.events⟩
    | .hint type key _ =>
        let kRes ← lowerExpr program function isMutable locals enable curTs key
        if !type.pointerFree program.enums then throw .invalidShape
        let result ← freshValue program.enums type
        validateValue program.enums enable (result.map ArithExpr.var)
        return ⟨result.map ArithExpr.var, kRes.nextTs, kRes.events⟩
    | .assertEq _ left right =>
        let lRes ← lowerExpr program function isMutable locals enable curTs left
        let rRes ← lowerExpr program function isMutable locals enable lRes.nextTs right
        if !lRes.value.type.pointerFree program.enums then throw .invalidShape
        constrainValue enable lRes.value rRes.value
        return ⟨.tuple [], rRes.nextTs, lRes.events ++ rRes.events⟩
    | .ptrEq left right =>
        let lRes ← lowerExpr program function isMutable locals enable curTs left
        let ⟨.ptr t₁, [a₁]⟩ := lRes.value | throw .invalidShape
        let rRes ← lowerExpr program function isMutable locals enable lRes.nextTs right
        let ⟨.ptr t₂, [a₂]⟩ := rRes.value | throw .invalidShape
        if t₁ ≠ t₂ then throw .invalidShape
        let eq ← equalIndicator (.sub a₁ a₂)
        return ⟨.field eq, rRes.nextTs, lRes.events ++ rRes.events⟩
    | .mutPtrEq left right =>
        let lRes ← lowerExpr program function isMutable locals enable curTs left
        let ⟨.mutPtr t₁, [a₁]⟩ := lRes.value | throw .invalidShape
        let rRes ← lowerExpr program function isMutable locals enable lRes.nextTs right
        let ⟨.mutPtr t₂, [a₂]⟩ := rRes.value | throw .invalidShape
        if t₁ ≠ t₂ then throw .invalidShape
        let eq ← equalIndicator (.sub a₁ a₂)
        return ⟨.field eq, rRes.nextTs, lRes.events ++ rRes.events⟩
    | .binary op left right =>
        let lRes ← lowerExpr program function isMutable locals enable curTs left
        let lPoly ← asField lRes.value
        let rRes ← lowerExpr program function isMutable locals enable lRes.nextTs right
        let rPoly ← asField rRes.value
        match op with
        | .add => return ⟨.field (.add lPoly rPoly), rRes.nextTs, lRes.events ++ rRes.events⟩
        | .sub => return ⟨.field (.sub lPoly rPoly), rRes.nextTs, lRes.events ++ rRes.events⟩
        | .mul => return ⟨.field (.mul lPoly rPoly), rRes.nextTs, lRes.events ++ rRes.events⟩
        | .div =>
            let inverse ← fresh
            guarded enable (.sub (.mul rPoly (.var inverse)) (.const 1))
            return ⟨.field (.mul lPoly (.var inverse)), rRes.nextTs, lRes.events ++ rRes.events⟩
    | .call name args =>
        let some callee := program.findSignature? name
          | throw (.invalidProgram (.unknownFunction function name))
        if callee.isMutable && !isMutable then throw .invalidShape
        let (argVals, tArgs, evsArgs) ←
          lowerArgs program function isMutable locals enable curTs args
        if argVals.map MutWireValue.type ≠ callee.params.map Prod.snd then throw .invalidShape
        let result ← freshValue program.enums callee.result
        boolean enable
        validateValues program.enums enable argVals
        validateValue program.enums enable (result.map ArithExpr.var)
        if callee.isMutable then
          let tAfter ← fresh
          let send : MutSend F := ⟨name, argVals, result, some (tArgs, tAfter), enable⟩
          emitSend send
          return ⟨result.map ArithExpr.var, .var tAfter, evsArgs ++ [.call send]⟩
        else
          let send : MutSend F := ⟨name, argVals, result, none, enable⟩
          emitSend send
          return ⟨result.map ArithExpr.var, tArgs, evsArgs⟩
    | .matchValue scrutinee arms =>
        liftM (checkPatterns program.enums function arms [])
        let type ← liftM ((inferType program function isMutable
          (locals.map fun (name, value) => (name, value.type)) expr).mapError
            MutCompileError.invalidProgram)
        let sRes ← lowerExpr program function isMutable locals enable curTs scrutinee
        let result ← freshValue program.enums type
        validateValue program.enums enable (result.map ArithExpr.var)
        if isMutable then
          let tJoin ← fresh
          let armInfo ← lowerArms program function true locals sRes.value sRes.nextTs
            (result.map ArithExpr.var) (some (.var tJoin)) enable arms
          let selectors := armInfo.map Prod.fst
          excludePairs selectors
          constrain (.sub (selectors.foldl ArithExpr.add (.const 0)) enable)
          return ⟨result.map ArithExpr.var, .var tJoin, sRes.events ++ [.choice armInfo]⟩
        else
          let armInfo ← lowerArms program function false locals sRes.value sRes.nextTs
            (result.map ArithExpr.var) none enable arms
          let selectors := armInfo.map Prod.fst
          excludePairs selectors
          constrain (.sub (selectors.foldl ArithExpr.add (.const 0)) enable)
          return ⟨result.map ArithExpr.var, sRes.nextTs, []⟩
  termination_by sizeOf expr

  def lowerArgs [Field F] [DecidableEq F] (program : MutProgram F) (function : String)
      (isMutable : Bool) (locals : Locals F) (enable : ArithExpr F) (curTs : ArithExpr F)
      (args : List (MutExpr F)) :
      Build F (List (Symbolic F) × ArithExpr F × List (MutEvent F)) := do
    match args with
    | [] => return ([], curTs, [])
    | arg :: rest =>
        let hRes ← lowerExpr program function isMutable locals enable curTs arg
        let (tVals, tTs, tEvs) ←
          lowerArgs program function isMutable locals enable hRes.nextTs rest
        return (hRes.value :: tVals, tTs, hRes.events ++ tEvs)
  termination_by sizeOf args

  def lowerArms [Field F] [DecidableEq F] (program : MutProgram F) (function : String)
      (isMutable : Bool) (locals : Locals F) (scrutinee : Symbolic F) (scrutTs : ArithExpr F)
      (result : Symbolic F) (tJoinOpt : Option (ArithExpr F)) (remaining : ArithExpr F)
      (arms : List (MutPattern F × MutExpr F)) :
      Build F (List (ArithExpr F × List (MutEvent F))) := do
    match arms with
    | [] => return []
    | (pattern, body) :: rest =>
        let (test, bindings) ← lowerPattern program.enums pattern scrutinee
        let selector := ArithExpr.var (← fresh)
        boolean selector
        constrain (.sub selector (.mul remaining test))
        let bRes ← lowerExpr program function isMutable (bindings ++ locals) selector scrutTs body
        constrainValue selector result bRes.value
        match tJoinOpt with
        | some tJoin => guarded selector (.sub tJoin bRes.nextTs)
        | none => pure ()
        if pattern.irrefutable program.enums then return [(selector, bRes.events)]
        let restInfo ← lowerArms program function isMutable locals scrutinee scrutTs result
          tJoinOpt (.mul remaining (.sub (.const 1) test)) rest
        return (selector, bRes.events) :: restInfo
  termination_by sizeOf arms
end

/-- Compile a single `MutFunction` into a `MutChip`. -/
def lowerFunction [Field F] [DecidableEq F] (program : MutProgram F) (func : MutFunction F) :
    Except MutCompileError (MutChip F) := do
  if func.isMutable then
    let build : Build F (List (MutWireValue Var) × MutWireValue Var × Var × Lowered F) := do
      let inputs ← freshValues program.enums (func.params.map Prod.snd)
      let output ← freshValue program.enums func.result
      let tInVar ← fresh
      validateValues program.enums (.const 1) (inputs.map (MutWireValue.map ArithExpr.var))
      validateValue program.enums (.const 1) (output.map ArithExpr.var)
      let locals := (func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))
      let entryTs : ArithExpr F := .add (.var tInVar) (.const 1)
      let lowered ← lowerExpr program func.name true locals (.const 1) entryTs func.body
      constrainValue (.const 1) (output.map ArithExpr.var) lowered.value
      return (inputs, output, tInVar, lowered)
    let ((inputs, output, tInVar, lowered), state) ← build.run {}
    return {
      name := func.name
      isMutable := true
      inputs := inputs
      output := output.map ArithExpr.var
      tIn := some tInVar
      tOut := some lowered.nextTs
      numVars := state.nextVar
      constraints := state.constraints.toList
      sends := state.sends.toList
      memory := state.memory.toList
      ramOps := state.ramOps.toList
      tsChecks := state.tsChecks.toList
      rangeChecks := state.rangeChecks.toList
      sliceInits := state.sliceInits.toList
      events := lowered.events
    }
  else
    let build : Build F (List (MutWireValue Var) × MutWireValue Var × Lowered F) := do
      let inputs ← freshValues program.enums (func.params.map Prod.snd)
      let output ← freshValue program.enums func.result
      validateValues program.enums (.const 1) (inputs.map (MutWireValue.map ArithExpr.var))
      validateValue program.enums (.const 1) (output.map ArithExpr.var)
      let locals := (func.params.map Prod.fst).zip (inputs.map (MutWireValue.map ArithExpr.var))
      let lowered ← lowerExpr program func.name false locals (.const 1) (.const 0) func.body
      constrainValue (.const 1) (output.map ArithExpr.var) lowered.value
      return (inputs, output, lowered)
    let ((inputs, output, lowered), state) ← build.run {}
    return {
      name := func.name
      isMutable := false
      inputs := inputs
      output := output.map ArithExpr.var
      tIn := none
      tOut := none
      numVars := state.nextVar
      constraints := state.constraints.toList
      sends := state.sends.toList
      memory := state.memory.toList
      ramOps := state.ramOps.toList
      tsChecks := state.tsChecks.toList
      rangeChecks := state.rangeChecks.toList
      sliceInits := state.sliceInits.toList
      events := lowered.events
    }

end Compiler

def checkMutEnumTags (F : Type) [NatCast F] [DecidableEq F] (declaration : MutEnumDecl) :
    Except MutCompileError Unit :=
  if ((List.range declaration.constructors.length).map (fun i : Nat => (i : F))).Nodup then
    pure ()
  else throw (.tagCollision declaration.name)

def checkMutChips (seen : List String) : List (MutChip F) → Except MutCompileError Unit
  | [] => .ok ()
  | chip :: chips => do
      if chip.name ∈ seen then throw .invalidShape
      if !chip.wellFormed then throw .invalidShape
      checkMutChips (chip.name :: seen) chips

/-- Compile a `MutProgram` into a certified `MutSystem`. -/
def compile [Field F] [DecidableEq F] (program : MutProgram F) :
    Except MutCompileError (MutSystem F) := do
  let _ ← (typecheck program).mapError MutCompileError.invalidProgram
  for declaration in program.enums do checkMutEnumTags F declaration
  let chips ← program.functions.mapM (Compiler.lowerFunction program)
  let _ ← checkMutChips [] chips
  return ⟨chips, program.enums, program.tables, program.maps, program.noMemoize⟩

end Aiur.Mutable.Circuit
