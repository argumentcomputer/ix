import Aiur.Mutable.Typecheck
import Aiur.Mutable.Memory
import Mathlib.Algebra.Field.Defs

set_option backward.do.legacy false

/-! # Mutable Aiur Runtime Operations & Typing Invariants (`Aiur.Mutable.Runtime`)

Runtime environments, hints, errors, primitive operations (`evalAssertEq`,
`evalPtrEq`, `evalMutPtrEq`, `loadValue`, `allocRam`, `readRam`, `writeRam`,
`prepareCall`), and pattern/argument typing lemmas shared by the evaluator and
big-step semantics.
-/

namespace Aiur.Mutable

abbrev MutEnvironment (F : Type) (Address : Type := F) := List (String × MutValue F Address)

def environmentTypes (locals : MutEnvironment F A) : List (String × MutTy) :=
  locals.map fun binding => (binding.1, binding.2.type)

@[simp] theorem environmentTypes_append (left right : MutEnvironment F A) :
    environmentTypes (left ++ right) = environmentTypes left ++ environmentTypes right :=
  List.map_append

def MutEnvironment.WellFormed (decls : MutDeclarations) (locals : MutEnvironment F A) : Prop :=
  ∀ binding ∈ locals, binding.2.wellFormed decls = true

@[simp] theorem MutEnvironment.wellFormed_append {decls : MutDeclarations}
    {left right : MutEnvironment F A} :
    (left ++ right).WellFormed decls ↔ left.WellFormed decls ∧ right.WellFormed decls := by
  simp [WellFormed, or_imp, forall_and]

inductive MutHintError where
  | unavailable
  | invalidValue (expected actual : MutTy)
  | message (text : String)
  deriving Repr, BEq, DecidableEq

abbrev MutHintFunction (F : Type) := MutConstant F → Except MutHintError (MutConstant F)
abbrev MutHintDispatcher (F : Type) := String → MutHintFunction F

def MutHintDispatcher.provide (dispatcher : MutHintDispatcher F) (channel : String)
    (key : MutSourceValue F) : Except MutHintError (MutConstant F) := do
  let some key := key.toConstant? | throw (.message "hint key contains pointers")
  dispatcher channel key

abbrev MutHintProvider (F : Type) (decls : MutDeclarations) :=
  String → MutSourceValue F → (type : MutTy) →
    Except MutHintError { value : MutConstant F // value.WellTyped decls type }

namespace MutHintProvider

def unavailable : MutHintProvider F decls := fun _ _ _ => .error .unavailable

def checked (decls : MutDeclarations) (dispatcher : MutHintDispatcher F) :
    MutHintProvider F decls :=
  fun channel key type => do
    let value ← dispatcher.provide channel key
    if valid : value.hasType decls type = true then return ⟨value, valid⟩
    else throw (.invalidValue type value.type)

end MutHintProvider

inductive MutEvalError where
  | invalidProgram (error : MutCheckError)
  | unknownFunction (name : String)
  | arityMismatch (function : String) (expected actual : Nat)
  | argumentTypeMismatch (function : String) (expected actual : MutTy)
  | unboundVariable (name : String)
  | expectedField
  | expectedTuple
  | expectedPointer
  | expectedMutPointer
  | expectedMutSlice
  | sliceInvalidNat
  | sliceBoundsExceeded (index limit : Nat)
  | malformedValue (type : MutTy)
  | danglingPointer (address : Nat)
  | danglingMutPointer (address : Nat)
  | memoryTypeMismatch (expected actual : MutTy)
  | ramTypeMismatch (expected actual : MutTy)
  | projectionBounds (index size : Nat)
  | patternMismatch
  | divisionByZero
  | noMatchingArm
  | outOfFuel
  | missingMapInput (name : String)
  | invalidMap (name : String)
  | hint (error : MutHintError)
  | assertionFailed (message : Option String)
  | pointerEquality
  deriving Repr, BEq, DecidableEq

def evalAssertEq [DecidableEq F] [DecidableEq A] (assertion : Aiur.Assertion)
    (left right : MutValue F A) : Except MutEvalError (MutValue F A) :=
  if left.pointerFree && right.pointerFree then
    if left = right then .ok (.tuple []) else .error (.assertionFailed assertion.message)
  else .error .pointerEquality

theorem evalAssertEq_ok [DecidableEq F] [DecidableEq A] {assertion : Aiur.Assertion}
    {left right result : MutValue F A} :
    evalAssertEq assertion left right = .ok result ↔
      left.pointerFree = true ∧ left = right ∧ result = .tuple [] := by
  by_cases free : left.pointerFree = true
  · by_cases same : left = right
    · subst right; simp [evalAssertEq, free, eq_comm]
    · by_cases other : right.pointerFree = true <;> simp [evalAssertEq, free, same, other]
  · simp [evalAssertEq, free]

/-- Typed immutable pointer equality: requires two in-bounds heap pointers of identical
target type and returns `1` on equal addresses, `0` otherwise. -/
def evalPtrEq [Field F] (heap : MutHeap F) (left right : MutSourceValue F) :
    Except MutEvalError (MutSourceValue F) :=
  match left, right with
  | .ptr t₁ a₁, .ptr t₂ a₂ =>
      if t₁ ≠ t₂ then .error (.memoryTypeMismatch t₁ t₂)
      else if a₁ ≥ heap.length then .error (.danglingPointer a₁)
      else if a₂ ≥ heap.length then .error (.danglingPointer a₂)
      else .ok (.field (if a₁ = a₂ then 1 else 0))
  | _, _ => .error .expectedPointer

theorem evalPtrEq_ok [Field F] {heap : MutHeap F} {left right result : MutSourceValue F} :
    evalPtrEq heap left right = .ok result ↔
      ∃ target a₁ a₂, left = .ptr target a₁ ∧ right = .ptr target a₂ ∧
        a₁ < heap.length ∧ a₂ < heap.length ∧
        result = .field (if a₁ = a₂ then 1 else 0) := by
  cases left <;> cases right <;> simp [evalPtrEq]
  rename_i t₁ a₁ t₂ a₂
  constructor
  · intro h
    by_cases ht : t₁ = t₂
    · subst ht
      by_cases h1 : a₁ < heap.length
      · by_cases h2 : a₂ < heap.length
        · have h1' : ¬ heap.length ≤ a₁ := by omega
          have h2' : ¬ heap.length ≤ a₂ := by omega
          simp only [↓reduceIte, h1', h2', Except.ok.injEq] at h
          exact ⟨rfl, h1, h2, h.symm⟩
        · have h1' : ¬ heap.length ≤ a₁ := by omega
          have h2' : heap.length ≤ a₂ := by omega
          simp [h1', h2'] at h
      · have h1' : heap.length ≤ a₁ := by omega
        simp [h1'] at h
    · simp [ht] at h
  · rintro ⟨rfl, h1, h2, rfl⟩
    have h1' : ¬ heap.length ≤ a₁ := by omega
    have h2' : ¬ heap.length ≤ a₂ := by omega
    simp [h1', h2']

/-- Typed mutable pointer equality: requires two in-bounds RAM pointers of identical
target type and returns `1` iff their RAM addresses are literally equal. -/
def evalMutPtrEq [Field F] (ram : MutRam F) (left right : MutSourceValue F) :
    Except MutEvalError (MutSourceValue F) :=
  match left, right with
  | .mutPtr t₁ a₁, .mutPtr t₂ a₂ =>
      if t₁ ≠ t₂ then .error (.ramTypeMismatch t₁ t₂)
      else if a₁ ≥ ram.length then .error (.danglingMutPointer a₁)
      else if a₂ ≥ ram.length then .error (.danglingMutPointer a₂)
      else .ok (.field (if a₁ = a₂ then 1 else 0))
  | _, _ => .error .expectedMutPointer

theorem evalMutPtrEq_ok [Field F] {ram : MutRam F} {left right result : MutSourceValue F} :
    evalMutPtrEq ram left right = .ok result ↔
      ∃ target a₁ a₂, left = .mutPtr target a₁ ∧ right = .mutPtr target a₂ ∧
        a₁ < ram.length ∧ a₂ < ram.length ∧
        result = .field (if a₁ = a₂ then 1 else 0) := by
  cases left <;> cases right <;> simp [evalMutPtrEq]
  rename_i t₁ a₁ t₂ a₂
  constructor
  · intro h
    by_cases ht : t₁ = t₂
    · subst ht
      by_cases h1 : a₁ < ram.length
      · by_cases h2 : a₂ < ram.length
        · have h1' : ¬ ram.length ≤ a₁ := by omega
          have h2' : ¬ ram.length ≤ a₂ := by omega
          simp only [↓reduceIte, h1', h2', Except.ok.injEq] at h
          exact ⟨rfl, h1, h2, h.symm⟩
        · have h1' : ¬ ram.length ≤ a₁ := by omega
          have h2' : ram.length ≤ a₂ := by omega
          simp [h1', h2'] at h
      · have h1' : ram.length ≤ a₁ := by omega
        simp [h1'] at h
    · simp [ht] at h
  · rintro ⟨rfl, h1, h2, rfl⟩
    have h1' : ¬ ram.length ≤ a₁ := by omega
    have h2' : ¬ ram.length ≤ a₂ := by omega
    simp [h1', h2']

def selectArm [DecidableEq F] (value : MutValue F Address) :
    List (MutPattern F × MutExpr F) → Option (MutEnvironment F Address × MutExpr F)
  | [] => none
  | (pattern, body) :: rest =>
      match pattern.bindings value with
      | some bindings => some (bindings, body)
      | none => selectArm value rest

/-- Exclusive upper bound (`2 ^ 48`) on slice lengths, indices, and subslice offsets,
matching the 48-bit timestamp/range-check limb bound of Mutable Aiur circuits. -/
def sliceBound : Nat := 2 ^ 48

/-- Certified partial decoder from field elements to natural numbers, used by the
executable evaluator to decode slice lengths, indices, and subslice bounds. -/
structure MutNatDecoder (F : Type) [NatCast F] where
  toNat : F → Option Nat
  sound : ∀ x n, toNat x = some n → x = (n : F)

namespace MutNatDecoder

/-- Default decoder rejecting all field-to-`Nat` conversions (for slice-free evaluation
over an arbitrary `[Field F]`). -/
def none [NatCast F] : MutNatDecoder F where
  toNat _ := Option.none
  sound _ _ h := by cases h

/-- A decoder is complete below `sliceBound` when every canonical cast `(n : F)` with
`n < sliceBound` decodes back to `some n`. -/
def Complete [NatCast F] (dec : MutNatDecoder F) : Prop :=
  ∀ n < sliceBound, dec.toNat (n : F) = some n

/-- Linear-search certified decoder for small natural numbers `< bound`,
polymorphic over any `[NatCast F] [DecidableEq F]`. -/
def ofBounded [NatCast F] [DecidableEq F] (bound : Nat) : MutNatDecoder F where
  toNat x := (List.range bound).find? (fun n => decide (x = (n : F)))
  sound x n h := by
    simpa using List.find?_some h

end MutNatDecoder

/-- Decode a field value into a bounded natural number `< sliceBound` using `natDec`. -/
def decodeFieldNat [NatCast F] (natDec : MutNatDecoder F) :
    MutSourceValue F → Except MutEvalError Nat
  | .field x =>
      match natDec.toNat x with
      | some n =>
          if n < sliceBound then .ok n else .error (.sliceBoundsExceeded n sliceBound)
      | none => .error .sliceInvalidNat
  | _ => .error .expectedField

theorem decodeFieldNat_ok [NatCast F] {natDec : MutNatDecoder F} {val : MutSourceValue F} {n : Nat}
    (h : decodeFieldNat natDec val = .ok n) :
    val = .field (n : F) ∧ n < sliceBound := by
  cases val with
  | tuple | ptr | mutPtr | mutSlice | construct => simp [decodeFieldNat] at h
  | field x =>
      simp only [decodeFieldNat] at h
      cases hdec : natDec.toNat x with
      | none => simp [hdec] at h
      | some m =>
          simp only [hdec] at h
          split at h
          · cases h
            exact ⟨congrArg MutValue.field (natDec.sound x n hdec), ‹_›⟩
          · cases h

theorem decodeFieldNat_of_complete [NatCast F] {natDec : MutNatDecoder F}
    (hComp : natDec.Complete) {n : Nat} (hn : n < sliceBound) :
    decodeFieldNat natDec (.field (n : F)) = .ok n := by
  simp [decodeFieldNat, hComp n hn, hn]

def evalNeg [Field F] : MutValue F Address → Except MutEvalError (MutValue F Address)
  | .field x => .ok (.field (-x))
  | .tuple _ | .ptr _ _ | .mutPtr _ _ | .mutSlice _ _ _ | .construct _ _ _ => .error .expectedField

def evalBinOp [Field F] [DecidableEq F] (op : Aiur.BinOp) :
    MutValue F Address → MutValue F Address → Except MutEvalError (MutValue F Address)
  | .field x, .field y =>
      match op with
      | .add => .ok (.field (x + y))
      | .sub => .ok (.field (x - y))
      | .mul => .ok (.field (x * y))
      | .div => if y = 0 then .error .divisionByZero else .ok (.field (x / y))
  | _, _ => .error .expectedField

def projectValue (value : MutValue F Address) (index : Nat) :
    Except MutEvalError (MutValue F Address) := do
  let .tuple items := value | throw .expectedTuple
  let some result := items[index]? | throw (.projectionBounds index items.length)
  return result

def lookupMap [DecidableEq F] (program : MutProgram F) (name : String)
    (args : List (MutValue F Address)) : Except MutEvalError (MutConstant F) := do
  let some map := program.findMap? name | throw (.unknownFunction name)
  if map.params.length != args.length then
    throw (.arityMismatch name map.params.length args.length)
  for (param, arg) in map.params.zip args do
    if param.2 ≠ arg.type then throw (.argumentTypeMismatch name param.2 arg.type)
    if !arg.wellFormed program.enums then throw (.malformedValue arg.type)
  let some key := (MutValue.tuple args).toConstant? | throw (.missingMapInput name)
  let some (_, result) := (program.mapRows map).find? (fun row => decide (row.1 = key))
    | throw (.missingMapInput name)
  if !result.hasType program.enums map.result then throw (.invalidMap name)
  return result

def prepareCall [DecidableEq F] (program : MutProgram F) (name : String)
    (args : List (MutValue F Address)) :
    Except MutEvalError (MutEnvironment F Address × MutExpr F) := do
  let some fn := program.findFunction? name
    | return ([], (← lookupMap program name args).toExpr)
  if fn.params.length != args.length then
    throw (.arityMismatch name fn.params.length args.length)
  for (param, arg) in fn.params.zip args do
    if param.2 ≠ arg.type then throw (.argumentTypeMismatch name param.2 arg.type)
    if !arg.wellFormed program.enums then throw (.malformedValue arg.type)
  return ((fn.params.map Prod.fst).zip args, fn.body)

/-- Immutable heap load from a `ptr`. -/
def loadValue (heap : MutHeap F) : MutSourceValue F → Except MutEvalError (MutSourceValue F)
  | .ptr target address => do
      let some value := heap[address]? | throw (.danglingPointer address)
      if value.type ≠ target then throw (.memoryTypeMismatch target value.type)
      return value
  | _ => throw .expectedPointer

/-- Mutable RAM allocation: appends `value` and returns its fresh `mutPtr`. -/
def allocRam (ram : MutRam F) (value : MutSourceValue F) : MutSourceValue F × MutRam F :=
  (.mutPtr value.type ram.length, ram ++ [value])

/-- Mutable RAM read from a `mutPtr`, checking bounds and matching target type. -/
def readRam (ram : MutRam F) : MutSourceValue F → Except MutEvalError (MutSourceValue F)
  | .mutPtr target address => do
      let some value := ram[address]? | throw (.danglingMutPointer address)
      if value.type ≠ target then throw (.ramTypeMismatch target value.type)
      return value
  | _ => throw .expectedMutPointer

/-- Mutable RAM write to a `mutPtr`, checking bounds and preserving the cell's `MutTy`. -/
def writeRam (ram : MutRam F) (pointer value : MutSourceValue F) :
    Except MutEvalError (MutRam F) :=
  match pointer with
  | .mutPtr target address => do
      let some existing := ram[address]? | throw (.danglingMutPointer address)
      if existing.type ≠ target then throw (.ramTypeMismatch target existing.type)
      if value.type ≠ target then throw (.ramTypeMismatch target value.type)
      return ram.set address value
  | _ => throw .expectedMutPointer

/-- Mutable RAM slice allocation: allocates `len` contiguous cells initialized to `init`.
An empty slice (`len = 0`) returns canonical `(base = 0, len = 0)` without mutating RAM. -/
def allocSliceRam (ram : MutRam F) (init : MutSourceValue F) (len : Nat) :
    MutSourceValue F × MutRam F :=
  if len = 0 then (.mutSlice init.type 0 0, ram)
  else (.mutSlice init.type ram.length len, ram ++ List.replicate len init)

theorem allocSliceRam_eq (ram : MutRam F) (init : MutSourceValue F) (len : Nat) :
    allocSliceRam ram init len =
      (.mutSlice init.type (if len = 0 then 0 else ram.length) len,
       ram ++ List.replicate len init) := by
  cases len <;> simp [allocSliceRam]

/-- Pure read of a mutable slice's length as a field element. -/
def sliceLenVal [NatCast F] : MutSourceValue F → Except MutEvalError (MutSourceValue F)
  | .mutSlice _ _ len => .ok (.field (len : F))
  | _ => .error .expectedMutSlice

/-- Bounds-checked mutable RAM slice read at index `idx`. -/
def sliceReadRam (ram : MutRam F) (slice : MutSourceValue F) (idx : Nat) :
    Except MutEvalError (MutSourceValue F) :=
  match slice with
  | .mutSlice target base len => do
      if !(idx < len) then throw (.sliceBoundsExceeded idx len)
      let some value := ram[base + idx]? | throw (.danglingMutPointer (base + idx))
      if value.type ≠ target then throw (.ramTypeMismatch target value.type)
      return value
  | _ => throw .expectedMutSlice

/-- Bounds-checked mutable RAM slice write at index `idx`, preserving the cell's `MutTy`. -/
def sliceWriteRam (ram : MutRam F) (slice : MutSourceValue F) (idx : Nat)
    (value : MutSourceValue F) : Except MutEvalError (MutRam F) :=
  match slice with
  | .mutSlice target base len => do
      if !(idx < len) then throw (.sliceBoundsExceeded idx len)
      let some existing := ram[base + idx]? | throw (.danglingMutPointer (base + idx))
      if existing.type ≠ target then throw (.ramTypeMismatch target existing.type)
      if value.type ≠ target then throw (.ramTypeMismatch target value.type)
      return ram.set (base + idx) value
  | _ => throw .expectedMutSlice

/-- Pure bounds-checked subslice `[start, start + newLen)`. Empty subslices canonicalize
their base address to `0`. -/
def sliceSubVal (slice : MutSourceValue F) (start newLen : Nat) :
    Except MutEvalError (MutSourceValue F) :=
  match slice with
  | .mutSlice target base len =>
      if start + newLen ≤ len then
        .ok (.mutSlice target (if newLen == 0 then 0 else base + start) newLen)
      else .error (.sliceBoundsExceeded (start + newLen) len)
  | _ => .error .expectedMutSlice

/-! ### Runtime Inversion & Typing Lemmas -/

theorem loadValue_ok {heap : MutHeap F} {ptr result : MutSourceValue F}
    (h : loadValue heap ptr = .ok result) :
    ∃ target addr, ptr = .ptr target addr ∧ heap[addr]? = some result ∧ result.type = target := by
  cases ptr with
  | field | tuple | mutPtr | mutSlice | construct => simp [loadValue] at h
  | ptr target addr =>
      cases hget : heap[addr]? with
      | none => simp [loadValue, hget] at h
      | some v =>
          by_cases hty : v.type = target
          · simp [loadValue, hget, hty] at h
            subst h
            exact ⟨target, addr, rfl, hget, hty⟩
          · simp [loadValue, hget, hty] at h

theorem readRam_ok {ram : MutRam F} {ptr result : MutSourceValue F}
    (h : readRam ram ptr = .ok result) :
    ∃ target addr, ptr = .mutPtr target addr ∧ ram[addr]? = some result ∧ result.type = target := by
  cases ptr with
  | field | tuple | ptr | mutSlice | construct => simp [readRam] at h
  | mutPtr target addr =>
      cases hget : ram[addr]? with
      | none => simp [readRam, hget] at h
      | some v =>
          by_cases hty : v.type = target
          · simp [readRam, hget, hty] at h
            subst h
            exact ⟨target, addr, rfl, hget, hty⟩
          · simp [readRam, hget, hty] at h

theorem writeRam_ok {ram ram' : MutRam F} {ptr value : MutSourceValue F}
    (h : writeRam ram ptr value = .ok ram') :
    ∃ target addr existing,
      ptr = .mutPtr target addr ∧
      ram[addr]? = some existing ∧
      existing.type = target ∧
      value.type = target ∧
      ram' = ram.set addr value := by
  cases ptr with
  | field | tuple | ptr | mutSlice | construct => simp [writeRam] at h
  | mutPtr target addr =>
      cases hget : ram[addr]? with
      | none => simp [writeRam, hget] at h
      | some existing =>
          by_cases hex : existing.type = target
          · by_cases hv : value.type = target
            · simp [writeRam, hget, hex, hv] at h
              exact ⟨target, addr, existing, rfl, hget, hex, hv, h.symm⟩
            · simp [writeRam, hget, hex, hv] at h
          · simp [writeRam, hget, hex, bind, Except.bind] at h

theorem sliceLenVal_ok [NatCast F] {slice result : MutSourceValue F} :
    sliceLenVal slice = .ok result ↔
      ∃ target base len, slice = .mutSlice target base len ∧ result = .field (len : F) := by
  cases slice <;> simp [sliceLenVal]
  exact eq_comm

theorem sliceReadRam_ok {ram : MutRam F} {slice result : MutSourceValue F} {idx : Nat} :
    sliceReadRam ram slice idx = .ok result ↔
      ∃ target base len, slice = .mutSlice target base len ∧
        idx < len ∧ ram[base + idx]? = some result ∧ result.type = target := by
  cases slice with
  | field | tuple | ptr | mutPtr | construct => simp [sliceReadRam]
  | mutSlice target base len =>
      constructor
      · intro h
        by_cases hlt : idx < len
        · cases hget : ram[base + idx]? with
          | none => simp [sliceReadRam, hlt, hget] at h
          | some v =>
              by_cases hty : v.type = target
              · simp [sliceReadRam, hlt, hget, hty] at h
                subst h
                exact ⟨target, base, len, rfl, hlt, hget, hty⟩
              · simp [sliceReadRam, hlt, hget, hty] at h
        · simp [sliceReadRam, hlt, bind, Except.bind] at h
      · rintro ⟨_, _, _, hEq, hlt, hget, hty⟩
        cases hEq
        simp [sliceReadRam, hlt, hget, hty]

theorem sliceWriteRam_ok {ram ram' : MutRam F} {slice value : MutSourceValue F} {idx : Nat} :
    sliceWriteRam ram slice idx value = .ok ram' ↔
      ∃ target base len existing,
        slice = .mutSlice target base len ∧
        idx < len ∧
        ram[base + idx]? = some existing ∧
        existing.type = target ∧
        value.type = target ∧
        ram' = ram.set (base + idx) value := by
  cases slice with
  | field | tuple | ptr | mutPtr | construct => simp [sliceWriteRam]
  | mutSlice target base len =>
      constructor
      · intro h
        by_cases hlt : idx < len
        · cases hget : ram[base + idx]? with
          | none => simp [sliceWriteRam, hlt, hget] at h
          | some existing =>
              by_cases hex : existing.type = target
              · by_cases hv : value.type = target
                · simp [sliceWriteRam, hlt, hget, hex, hv] at h
                  exact ⟨target, base, len, existing, rfl, hlt, hget, hex, hv, h.symm⟩
                · simp [sliceWriteRam, hlt, hget, hex, hv] at h
              · simp [sliceWriteRam, hlt, hget, hex, bind, Except.bind] at h
        · simp [sliceWriteRam, hlt, bind, Except.bind] at h
      · rintro ⟨_, _, _, existing, hEq, hlt, hget, hex, hv, rfl⟩
        cases hEq
        simp [sliceWriteRam, hlt, hget, hex, hv]

theorem sliceSubVal_ok {slice result : MutSourceValue F} {start newLen : Nat} :
    sliceSubVal slice start newLen = .ok result ↔
      ∃ target base len, slice = .mutSlice target base len ∧
        start + newLen ≤ len ∧
        result = .mutSlice target (if newLen = 0 then 0 else base + start) newLen := by
  cases slice with
  | field | tuple | ptr | mutPtr | construct => simp [sliceSubVal]
  | mutSlice target base len =>
      constructor
      · intro h
        by_cases hle : start + newLen ≤ len
        · simp only [sliceSubVal, hle, ↓reduceIte, Except.ok.injEq] at h
          refine ⟨target, base, len, rfl, hle, ?_⟩
          simpa [beq_iff_eq] using h.symm
        · simp [sliceSubVal, hle] at h
      · rintro ⟨_, _, _, hEq, hle, rfl⟩
        cases hEq
        simp [sliceSubVal, hle, beq_iff_eq]

mutual
  theorem MutPattern.bindings_wellFormed [DecidableEq F] {decls : MutDeclarations}
      {pattern : MutPattern F} {value : MutValue F A} {locals : MutEnvironment F A}
      (formed : value.wellFormed decls = true) (matched : pattern.bindings value = some locals) :
      locals.WellFormed decls := by
    cases pattern with
    | wildcard =>
        simp only [MutPattern.bindings, Option.some.injEq] at matched
        subst locals; simp [MutEnvironment.WellFormed]
    | bind name =>
        simp only [MutPattern.bindings, Option.some.injEq] at matched
        subst locals
        simpa [MutEnvironment.WellFormed] using formed
    | literal _ =>
        cases value with
        | tuple | ptr | mutPtr | mutSlice | construct => simp [MutPattern.bindings] at matched
        | field _ =>
            simp only [MutPattern.bindings] at matched
            split at matched
            · cases matched; simp [MutEnvironment.WellFormed]
            · cases matched
    | tuple patterns =>
        cases value with
        | field | ptr | mutPtr | mutSlice | construct => simp [MutPattern.bindings] at matched
        | tuple values =>
            simp only [MutPattern.bindings] at matched
            exact MutPattern.bindingsList_wellFormed
              ((MutValue.wellFormed_tuple _ _).mp formed) matched
    | construct name ctor patterns =>
        cases value with
        | field | tuple | ptr | mutPtr | mutSlice => simp [MutPattern.bindings] at matched
        | construct _ _ values =>
            obtain ⟨_, _, _, valuesFormed⟩ := (MutValue.wellFormed_construct _ _ _ _).mp formed
            simp only [MutPattern.bindings] at matched
            split at matched
            · exact MutPattern.bindingsList_wellFormed valuesFormed matched
            · cases matched
  termination_by sizeOf pattern

  theorem MutPattern.bindingsList_wellFormed [DecidableEq F] {decls : MutDeclarations}
      {patterns : List (MutPattern F)} {values : List (MutValue F A)}
      {locals : MutEnvironment F A}
      (formed : ∀ value ∈ values, value.wellFormed decls = true)
      (matched : MutPattern.bindingsList patterns values = some locals) :
      locals.WellFormed decls := by
    cases patterns with
    | nil => cases values <;> simp_all [MutPattern.bindingsList, MutEnvironment.WellFormed]
    | cons pattern patterns =>
        cases values with
        | nil => simp [MutPattern.bindingsList] at matched
        | cons value values =>
            simp only [MutPattern.bindingsList] at matched
            obtain ⟨head, headRun, rest⟩ := Option.bind_eq_some_iff.mp matched
            obtain ⟨tail, tailRun, finished⟩ := Option.bind_eq_some_iff.mp rest
            simp only [Option.pure_def, Option.some.injEq] at finished
            subst locals
            exact MutEnvironment.wellFormed_append.mpr
              ⟨MutPattern.bindings_wellFormed (formed _ (by simp)) headRun,
                MutPattern.bindingsList_wellFormed (fun v h => formed v (by simp [h])) tailRun⟩
  termination_by sizeOf patterns
end

theorem selectArm_wellFormed [DecidableEq F] {decls : MutDeclarations}
    {value : MutValue F A} {arms : List (MutPattern F × MutExpr F)}
    {locals : MutEnvironment F A} {body : MutExpr F}
    (formed : value.wellFormed decls = true)
    (selected : selectArm value arms = some (locals, body)) :
    locals.WellFormed decls := by
  induction arms with
  | nil => simp [selectArm] at selected
  | cons arm arms ih =>
      rcases arm with ⟨pattern, _⟩
      cases matched : pattern.bindings value with
      | none => exact ih (by simpa [selectArm, matched] using selected)
      | some bindings =>
          simp [selectArm, matched] at selected
          rcases selected with ⟨rfl, rfl⟩
          exact MutPattern.bindings_wellFormed formed matched

theorem selectArm_mem [DecidableEq F] {value : MutValue F A}
    {arms : List (MutPattern F × MutExpr F)} {locals : MutEnvironment F A} {body : MutExpr F}
    (selected : selectArm value arms = some (locals, body)) :
    ∃ pat, (pat, body) ∈ arms := by
  induction arms with
  | nil => simp [selectArm] at selected
  | cons arm arms ih =>
      rcases arm with ⟨pattern, branch⟩
      cases matched : pattern.bindings value with
      | none =>
          obtain ⟨pat, hmem⟩ := ih (by simpa [selectArm, matched] using selected)
          exact ⟨pat, List.mem_cons_of_mem _ hmem⟩
      | some _ =>
          simp [selectArm, matched] at selected
          rcases selected with ⟨_, rfl⟩
          exact ⟨pattern, List.mem_cons_self⟩

mutual
  theorem patternTypes_bindings [DecidableEq F] {decls : MutDeclarations} {caller : String}
      {pattern : MutPattern F} {value : MutValue F A} {types : List (String × MutTy)}
      {bindings : MutEnvironment F A}
      (checked : patternTypes decls caller pattern value.type = .ok types)
      (formed : value.wellFormed decls = true)
      (matched : pattern.bindings value = some bindings) :
      environmentTypes bindings = types := by
    cases pattern with
    | wildcard =>
        simp only [patternTypes, Aiur.except_pure_ok] at checked
        simp only [MutPattern.bindings, Option.some.injEq] at matched
        subst types; subst bindings; rfl
    | bind name =>
        simp only [patternTypes, Aiur.except_pure_ok] at checked
        simp only [MutPattern.bindings, Option.some.injEq] at matched
        subst types; subst bindings; rfl
    | literal _ =>
        cases value with
        | tuple | ptr | mutPtr | mutSlice | construct => simp [MutPattern.bindings] at matched
        | field _ =>
            simp [patternTypes, MutValue.type, requireType, bind, Except.bind, pure,
              Except.pure] at checked
            subst types
            simp only [MutPattern.bindings] at matched
            split at matched
            · cases matched; rfl
            · cases matched
    | tuple patterns =>
        cases value with
        | field | ptr | mutPtr | mutSlice | construct => simp [MutPattern.bindings] at matched
        | tuple values =>
            simp only [MutPattern.bindings] at matched
            simp only [patternTypes, MutValue.type] at checked
            split at checked
            · simp [bind, Except.bind] at checked
            · exact patternTypesList_bindings checked
                ((MutValue.wellFormed_tuple _ _).mp formed) matched
    | construct name ctor patterns =>
        cases value with
        | field | ptr | mutPtr | mutSlice | tuple => simp [MutPattern.bindings] at matched
        | construct _ _ values =>
            simp only [MutPattern.bindings] at matched
            split at matched
            · rename_i same
              rcases same with ⟨rfl, rfl⟩
              obtain ⟨_, found, shapes, valuesFormed⟩ :=
                (MutValue.wellFormed_construct _ _ _ _).mp formed
              simp only [patternTypes, MutValue.type, requireType, ↓reduceIte, found,
                bind, Except.bind] at checked
              split at checked
              · cases checked
              · rw [← shapes] at checked
                exact patternTypesList_bindings checked valuesFormed matched
            · cases matched
  termination_by sizeOf pattern

  theorem patternTypesList_bindings [DecidableEq F] {decls : MutDeclarations} {caller : String}
      {patterns : List (MutPattern F)} {values : List (MutValue F A)}
      {types : List (String × MutTy)} {bindings : MutEnvironment F A}
      (checked : patternTypesList decls caller patterns (values.map MutValue.type) = .ok types)
      (formed : ∀ value ∈ values, value.wellFormed decls = true)
      (matched : MutPattern.bindingsList patterns values = some bindings) :
      environmentTypes bindings = types := by
    cases patterns with
    | nil =>
        cases values with
        | nil =>
            simp only [patternTypesList, List.map_nil, Aiur.except_pure_ok] at checked
            simp only [MutPattern.bindingsList, Option.some.injEq] at matched
            subst types; subst bindings; rfl
        | cons => simp [MutPattern.bindingsList] at matched
    | cons pattern patterns =>
        cases values with
        | nil => simp [MutPattern.bindingsList] at matched
        | cons value values =>
            simp only [patternTypesList, List.map_cons] at checked
            obtain ⟨headTypes, headRun, rest⟩ := Aiur.except_bind_ok.mp checked
            obtain ⟨tailTypes, tailRun, finished⟩ := Aiur.except_bind_ok.mp rest
            obtain rfl := Aiur.except_pure_ok.mp finished
            cases headMatch : pattern.bindings value with
            | none => simp [MutPattern.bindingsList, headMatch] at matched
            | some headBindings =>
                cases tailMatch : MutPattern.bindingsList patterns values with
                | none => simp [MutPattern.bindingsList, headMatch, tailMatch] at matched
                | some tailBindings =>
                    simp [MutPattern.bindingsList, headMatch, tailMatch] at matched
                    subst bindings
                    rw [environmentTypes_append,
                      patternTypes_bindings headRun (formed _ (by simp)) headMatch,
                      patternTypesList_bindings tailRun
                        (fun v h => formed v (by simp [h])) tailMatch]
  termination_by sizeOf patterns
end

theorem checkArms_selected [DecidableEq F] {program : MutProgram F} {caller : String}
    {allowMut : Bool} {locals : List (String × MutTy)} {value : MutValue F A} {type : MutTy}
    {arms : List (MutPattern F × MutExpr F)} {bindings : MutEnvironment F A} {body : MutExpr F}
    (checked : checkArms program caller allowMut locals value.type type arms = .ok ())
    (formed : value.wellFormed program.enums = true)
    (selected : selectArm value arms = some (bindings, body)) :
    inferType program caller allowMut (environmentTypes bindings ++ locals) body = .ok type := by
  induction arms with
  | nil => simp [selectArm] at selected
  | cons arm arms ih =>
      rcases arm with ⟨pattern, branch⟩
      simp only [checkArms] at checked
      obtain ⟨types, patternRun, rest⟩ := Aiur.except_bind_ok.mp checked
      obtain ⟨branchType, branchRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨finished, sameRun, tailRun⟩ := Aiur.except_bind_ok.mp rest
      cases finished
      have same := requireType_ok sameRun
      subst branchType
      cases matched : pattern.bindings value with
      | none => exact ih tailRun (by simpa only [selectArm, matched] using selected)
      | some actual =>
          simp only [selectArm, matched, Option.some.injEq, Prod.mk.injEq] at selected
          obtain ⟨rfl, rfl⟩ := selected
          rw [patternTypes_bindings (checkPattern_types patternRun) formed matched]
          exact branchRun

theorem checked_arguments_types (decls : MutDeclarations) (name : String)
    (params : List (String × MutTy)) (args : List (MutValue F A))
    (arity : params.length = args.length)
    (checked : (forIn (params.zip args) PUnit.unit (fun pair _ =>
      if pair.1.2 ≠ pair.2.type then
        Except.error (.argumentTypeMismatch name pair.1.2 pair.2.type)
      else if !pair.2.wellFormed decls then Except.error (.malformedValue pair.2.type)
      else Except.ok (ForInStep.yield PUnit.unit))
      : Except MutEvalError PUnit) = .ok PUnit.unit) :
    params.map Prod.snd = args.map MutValue.type ∧
      (∀ arg ∈ args, arg.wellFormed decls = true) := by
  induction params generalizing args with
  | nil => cases args <;> simp_all
  | cons param params ih =>
      cases args with
      | nil => simp at arity
      | cons arg args =>
          have restArity : params.length = args.length := by simpa using arity
          by_cases same : param.2 = arg.type
          · cases formed : arg.wellFormed decls with
            | false =>
                simp [List.zip_cons_cons, List.forIn_cons, same, formed, bind,
                  Except.bind] at checked
            | true =>
                simp [List.zip_cons_cons, List.forIn_cons, same, formed, bind,
                  Except.bind] at checked
                obtain ⟨types, forms⟩ := ih args restArity (by simpa using checked)
                exact ⟨by simp [same, types], by simpa [formed] using forms⟩
          · simp [List.zip_cons_cons, List.forIn_cons, same, bind, Except.bind] at checked

theorem lookupMap_spec [DecidableEq F] {program : MutProgram F} {name : String}
    {args : List (MutValue F A)} {value : MutConstant F}
    (found : lookupMap program name args = .ok value) :
    ∃ map, program.findMap? name = some map ∧ value.hasType program.enums map.result = true := by
  unfold lookupMap at found
  cases hmap : program.findMap? name with
  | none => simp [hmap] at found
  | some map =>
      simp only [hmap] at found
      split at found
      · simp [bind, Except.bind] at found
      · obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp found
        cases hkey : (MutValue.tuple args).toConstant? with
        | none => simp [hkey] at rest
        | some key =>
            simp only [hkey] at rest
            cases hrow : (program.mapRows map).find? (fun row => decide (row.1 = key)) with
            | none => simp [hrow] at rest
            | some pair =>
                rcases pair with ⟨_, res⟩
                simp only [hrow] at rest
                split at rest
                · simp [bind, Except.bind] at rest
                · rename_i hok
                  simp only [Aiur.except_pure_ok] at rest
                  subst value
                  exact ⟨map, rfl, by simpa using hok⟩

theorem prepareCall_spec [DecidableEq F] {program : MutProgram F} {name : String}
    {args : List (MutValue F A)} {locals : MutEnvironment F A} {body : MutExpr F}
    (prepared : prepareCall program name args = .ok (locals, body)) :
    (∃ fn, program.findFunction? name = some fn ∧
      fn.params.map Prod.snd = args.map MutValue.type ∧
      (∀ arg ∈ args, arg.wellFormed program.enums = true) ∧
      locals = (fn.params.map Prod.fst).zip args ∧ body = fn.body) ∨
    (∃ value, program.findFunction? name = none ∧ lookupMap program name args = .ok value ∧
      locals = [] ∧ body = value.toExpr) := by
  cases found : program.findFunction? name with
  | none =>
      right
      simp only [prepareCall, found] at prepared
      obtain ⟨value, lookup, finished⟩ := Aiur.except_bind_ok.mp prepared
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp finished)
      exact ⟨value, rfl, lookup, rfl, rfl⟩
  | some fn =>
      left
      by_cases arity : fn.params.length = args.length
      · simp only [prepareCall, found, arity, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at prepared
        obtain ⟨done, checked, finished⟩ := Aiur.except_bind_ok.mp prepared
        cases done
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp finished)
        have spec := checked_arguments_types program.enums name fn.params args arity (by
          simpa [bind, Except.bind, pure, Except.pure] using checked)
        exact ⟨fn, rfl, spec.1, spec.2, rfl, rfl⟩
      · simp [prepareCall, found, arity, bind, Except.bind] at prepared

theorem environmentTypes_zip_args {params : List (String × MutTy)} {args : List (MutValue F A)}
    (htypes : params.map Prod.snd = args.map MutValue.type) :
    environmentTypes ((params.map Prod.fst).zip args) = params := by
  induction params generalizing args with
  | nil => cases args <;> simp_all [environmentTypes]
  | cons param rest ih =>
      cases args with
      | nil => simp at htypes
      | cons arg args =>
          rcases param with ⟨pname, pty⟩
          simp only [List.map_cons, List.cons.injEq] at htypes
          simp only [environmentTypes, List.map_cons, List.zip_cons_cons, List.cons.injEq,
            Prod.mk.injEq, true_and]
          exact ⟨htypes.1.symm, ih htypes.2⟩

theorem wellFormed_zip_args {decls : MutDeclarations} {names : List String}
    {args : List (MutValue F A)} (hargs : ∀ arg ∈ args, arg.wellFormed decls = true) :
    MutEnvironment.WellFormed decls (names.zip args) := by
  intro pair hmem
  exact hargs pair.2 (List.of_mem_zip hmem).2

theorem prepareCall_noHints [DecidableEq F] {program : MutProgram F}
    (safe : program.noHints = true) {name : String} {args : List (MutValue F A)}
    {locals : MutEnvironment F A} {body : MutExpr F}
    (prepared : prepareCall program name args = .ok (locals, body)) : body.noHints = true := by
  rcases prepareCall_spec prepared with fnCase | mapCase
  · obtain ⟨fn, found, _, _, _, rfl⟩ := fnCase
    exact (by simpa [MutProgram.noHints] using safe : ∀ f ∈ program.functions, f.body.noHints = true)
      fn (List.mem_of_find?_eq_some found)
  · obtain ⟨value, _, _, _, rfl⟩ := mapCase
    exact value.toExpr_noHints

theorem selectArm_noHints [DecidableEq F] {value : MutValue F A}
    {arms : List (MutPattern F × MutExpr F)} {bindings : MutEnvironment F A} {body : MutExpr F}
    (safe : ∀ arm ∈ arms, arm.2.noHints = true)
    (selected : selectArm value arms = some (bindings, body)) : body.noHints = true := by
  obtain ⟨pat, hmem⟩ := selectArm_mem selected
  exact safe (pat, body) hmem

end Aiur.Mutable
