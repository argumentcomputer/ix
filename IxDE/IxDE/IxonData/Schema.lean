import IxCK.Address.Core

/-!
# `IxDE.IxonData.Schema` — Schema Types, Canonical Closed Values & Structured Errors

Defines the schema algebra (`DataType`, `FieldSpec`, `StructSpec`, `CtorSpec`,
`InductiveSpec`, `SchemaEnv`) and canonical closed values (`DataVal`) for the
IxDE 0.7 ergonomic `.ixon` pure-data/config profile.

Key canonicality invariant:
- Every `.structVal` stores fields in exact `StructSpec.fields` order with ALL
  omitted defaulted fields explicitly materialized.
- Every `.address` carries an exact `64 B` `B2M16` digest (`addr.hash.size = 64`).
- Pure `Init` + `IxCK.Address.Core` only (zero JSON, zero `IO`, zero `partial`).
-/

set_option autoImplicit false

namespace IxDE.IxonData

/-- Schema type language for pure-data `.ixon` configurations and records. -/
inductive DataType where
  | nat
  | int
  | bool
  | string
  | byteArray
  | address
  | list (elem : DataType)
  | array (elem : DataType)
  | option (elem : DataType)
  | prod (fst snd : DataType)
  | named (typeName : String)
  deriving DecidableEq, Repr, Inhabited

namespace DataType

/-- Render a `DataType` in Lean surface notation. -/
def render : DataType → String
  | .nat => "Nat"
  | .int => "Int"
  | .bool => "Bool"
  | .string => "String"
  | .byteArray => "ByteArray"
  | .address => "Address"
  | .list e => s!"List ({render e})"
  | .array e => s!"Array ({render e})"
  | .option e => s!"Option ({render e})"
  | .prod a b => s!"({render a} × {render b})"
  | .named n => n

end DataType

/-- Canonical closed pure-data value (normal form after bidirectional elaboration,
`let`-unfolding, `{ base with ... }` expansion, and schema-default materialization). -/
inductive DataVal where
  | nat (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | string (s : String)
  | byteArray (bs : ByteArray)
  | address (addr : Address)
  | list (elemTy : DataType) (elems : List DataVal)
  | array (elemTy : DataType) (elems : List DataVal)
  | option (elemTy : DataType) (val? : Option DataVal)
  | prod (fst snd : DataVal)
  | structVal (typeName : String) (fields : List (String × DataVal))
  | ctorVal (typeName : String) (ctorName : String) (args : List DataVal)
  deriving Inhabited

/-- Structural equality on `DataVal` (total, kernel-reducible, zero `partial`). -/
def DataVal.beq : DataVal → DataVal → Bool
  | .nat a, .nat b => a == b
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .string a, .string b => a == b
  | .byteArray a, .byteArray b => a.data == b.data
  | .address a, .address b => a.hash.data == b.hash.data
  | .list t1 xs, .list t2 ys => t1 == t2 && beqList xs ys
  | .array t1 xs, .array t2 ys => t1 == t2 && beqList xs ys
  | .option t1 a, .option t2 b =>
    t1 == t2 && match a, b with
      | none, none => true
      | some x, some y => DataVal.beq x y
      | _, _ => false
  | .prod a1 a2, .prod b1 b2 => DataVal.beq a1 b1 && DataVal.beq a2 b2
  | .structVal n1 fs1, .structVal n2 fs2 => n1 == n2 && beqFields fs1 fs2
  | .ctorVal t1 c1 as1, .ctorVal t2 c2 as2 => t1 == t2 && c1 == c2 && beqList as1 as2
  | _, _ => false
where
  beqList : List DataVal → List DataVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => DataVal.beq x y && beqList xs ys
    | _, _ => false
  beqFields : List (String × DataVal) → List (String × DataVal) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && DataVal.beq v1 v2 && beqFields xs ys
    | _, _ => false

instance : BEq DataVal := ⟨DataVal.beq⟩

/-- Specification of one `structure` field with optional schema default. -/
structure FieldSpec where
  name : String
  ty : DataType
  default? : Option DataVal := none
  deriving BEq, Inhabited

/-- Specification of a Lean `structure` data schema. -/
structure StructSpec where
  name : String
  ctorName : String := "mk"
  fields : List FieldSpec
  deriving BEq, Inhabited

/-- Specification of one constructor of an `inductive` enum / ADT schema. -/
structure CtorSpec where
  name : String
  argTys : List DataType := []
  deriving BEq, Inhabited

/-- Specification of a Lean `inductive` enum / tagged-union data schema. -/
structure InductiveSpec where
  name : String
  ctors : List CtorSpec
  deriving BEq, Inhabited

/-- A named schema declaration in `SchemaEnv`. -/
inductive TypeDecl where
  | structDecl (s : StructSpec)
  | inductDecl (e : InductiveSpec)
  deriving BEq, Inhabited

namespace TypeDecl

def name : TypeDecl → String
  | .structDecl s => s.name
  | .inductDecl e => e.name

end TypeDecl

/-- Registry of pure-data `structure` and `inductive` schemas. -/
structure SchemaEnv where
  decls : List TypeDecl := []
  deriving BEq, Inhabited

namespace SchemaEnv

def empty : SchemaEnv := ⟨[]⟩

def addStruct (env : SchemaEnv) (s : StructSpec) : SchemaEnv :=
  ⟨env.decls ++ [.structDecl s]⟩

def addInduct (env : SchemaEnv) (e : InductiveSpec) : SchemaEnv :=
  ⟨env.decls ++ [.inductDecl e]⟩

def findExact? (env : SchemaEnv) (name : String) : Option TypeDecl :=
  env.decls.find? (fun d => d.name == name)

/-- Resolve a type name either by exact full name or by unique trailing suffix
(e.g. `"NetSpec"` matching `"IxDE.Infra.NetSpec"` when unambiguous). -/
def resolveDecl? (env : SchemaEnv) (name : String) : Option TypeDecl :=
  match env.findExact? name with
  | some d => some d
  | none =>
    let suffix := "." ++ name
    let matches_ := env.decls.filter (fun d => d.name.endsWith suffix)
    match matches_ with
    | [d] => some d
    | _ => none

def findStruct? (env : SchemaEnv) (name : String) : Option StructSpec :=
  match env.resolveDecl? name with
  | some (.structDecl s) => some s
  | _ => none

def findInduct? (env : SchemaEnv) (name : String) : Option InductiveSpec :=
  match env.resolveDecl? name with
  | some (.inductDecl e) => some e
  | _ => none

def resolveTypeName? (env : SchemaEnv) (name : String) : Option String :=
  (env.resolveDecl? name).map TypeDecl.name

end SchemaEnv

/-- Structured fail-closed error type for `IxDE.IxonData`. -/
inductive IxonDataError where
  | parseError (msg : String)
  | forbiddenConstruct (kind : String) (detail : String)
  | unknownSchema (typeName : String)
  | schemaMismatch (headerType expectedType : String)
  | missingExpectedType (hint : String)
  | unknownField (structName fieldName : String)
  | duplicateField (structName fieldName : String)
  | missingRequiredField (structName fieldName : String)
  | unknownConstructor (typeName ctorName : String)
  | arityMismatch (ctorName : String) (expected found : Nat)
  | typeMismatch (expected : DataType) (detail : String)
  | malformedHash (raw : String) (reason : String)
  | byteOutOfRange (val : Nat)
  | invalidHexBytes (raw : String)
  | unsupportedSyntax (detail : String)
  | compileError (msg : String)
  | decodeError (msg : String)
  | fuelExhausted
  deriving BEq, Repr, Inhabited

def IxonDataError.render : IxonDataError → String
  | .parseError msg => s!"parse error: {msg}"
  | .forbiddenConstruct k d => s!"forbidden non-pure-data construct `{k}`: {d}"
  | .unknownSchema n => s!"unknown schema type `{n}`"
  | .schemaMismatch h e => s!"schema header `{h}` does not match expected type `{e}`"
  | .missingExpectedType h => s!"cannot infer type without schema or annotation: {h}"
  | .unknownField s f => s!"unknown field `{f}` for structure `{s}`"
  | .duplicateField s f => s!"duplicate field `{f}` in structure `{s}`"
  | .missingRequiredField s f => s!"missing required field `{f}` in structure `{s}` (no schema default)"
  | .unknownConstructor t c => s!"unknown constructor `.{c}` for type `{t}`"
  | .arityMismatch c e f => s!"constructor `{c}` expects {e} argument(s), got {f}"
  | .typeMismatch ty d => s!"type mismatch (expected `{ty.render}`): {d}"
  | .malformedHash r reason => s!"malformed B2M16 #hash `{r}`: {reason}"
  | .byteOutOfRange v => s!"byte literal {v} out of range (must be 0..255)"
  | .invalidHexBytes r => s!"invalid hex ByteArray literal `{r}`"
  | .unsupportedSyntax d => s!"unsupported syntax in pure-data .ixon profile: {d}"
  | .compileError m => s!"IxON v6 compile error: {m}"
  | .decodeError m => s!"IxON v6 decode error: {m}"
  | .fuelExhausted => "elaboration/check depth fuel exhausted"

instance : ToString IxonDataError := ⟨IxonDataError.render⟩

/-- Pure total type-checker validating that a canonical `DataVal` conforms to `ty` under `env`,
including exact `64 B` `B2M16` address width and canonical field order. -/
def checkDataVal (env : SchemaEnv) : Nat → DataType → DataVal → Bool
  | 0, _, _ => false
  | _ + 1, .nat, .nat _ => true
  | _ + 1, .int, .int _ => true
  | _ + 1, .bool, .bool _ => true
  | _ + 1, .string, .string _ => true
  | _ + 1, .byteArray, .byteArray _ => true
  | _ + 1, .address, .address a => a.hash.size == 64
  | fuel + 1, .list eTy, .list eTy' xs =>
    eTy == eTy' && checkList env fuel eTy xs
  | fuel + 1, .array eTy, .array eTy' xs =>
    eTy == eTy' && checkList env fuel eTy xs
  | fuel + 1, .option eTy, .option eTy' v? =>
    eTy == eTy' && match v? with
      | none => true
      | some v => checkDataVal env fuel eTy v
  | fuel + 1, .prod t1 t2, .prod v1 v2 =>
    checkDataVal env fuel t1 v1 && checkDataVal env fuel t2 v2
  | fuel + 1, .named tn, .structVal tn' fs =>
    match env.findStruct? tn with
    | some spec => spec.name == tn' && checkFields env fuel spec.fields fs
    | none => false
  | fuel + 1, .named tn, .ctorVal tn' cn args =>
    match env.findInduct? tn with
    | some ind =>
      if ind.name != tn' then false
      else match ind.ctors.find? (fun c => c.name == cn) with
        | some cs => checkArgList env fuel cs.argTys args
        | none => false
    | none => false
  | _ + 1, _, _ => false
where
  checkList (env : SchemaEnv) (fuel : Nat) (eTy : DataType) : List DataVal → Bool
    | [] => true
    | v :: vs => checkDataVal env fuel eTy v && checkList env fuel eTy vs
  checkFields (env : SchemaEnv) (fuel : Nat) : List FieldSpec → List (String × DataVal) → Bool
    | [], [] => true
    | f :: fs, (k, v) :: vs =>
      f.name == k && checkDataVal env fuel f.ty v && checkFields env fuel fs vs
    | _, _ => false
  checkArgList (env : SchemaEnv) (fuel : Nat) : List DataType → List DataVal → Bool
    | [], [] => true
    | t :: ts, v :: vs => checkDataVal env fuel t v && checkArgList env fuel ts vs
    | _, _ => false

theorem DataVal.beq_refl : ∀ v : DataVal, DataVal.beq v v = true := by
  intro v
  match v with
  | .nat _ | .int _ | .bool _ | .string _ | .byteArray _ | .address _ =>
    simp [DataVal.beq]
  | .list t xs =>
    simp only [DataVal.beq, beq_self_eq_true, Bool.true_and]
    exact beqList_refl xs
  | .array t xs =>
    simp only [DataVal.beq, beq_self_eq_true, Bool.true_and]
    exact beqList_refl xs
  | .option t none =>
    simp [DataVal.beq]
  | .option t (some x) =>
    simp only [DataVal.beq, beq_self_eq_true, Bool.true_and]
    exact DataVal.beq_refl x
  | .prod a b =>
    simp only [DataVal.beq, Bool.and_eq_true]
    exact ⟨DataVal.beq_refl a, DataVal.beq_refl b⟩
  | .structVal tn fs =>
    simp only [DataVal.beq, beq_self_eq_true, Bool.true_and]
    exact beqFields_refl fs
  | .ctorVal tn cn args =>
    simp only [DataVal.beq, beq_self_eq_true, Bool.true_and]
    exact beqList_refl args
where
  beqList_refl : ∀ xs : List DataVal, DataVal.beq.beqList xs xs = true
    | [] => rfl
    | x :: xs => by
      simp only [DataVal.beq.beqList, Bool.and_eq_true]
      exact ⟨DataVal.beq_refl x, beqList_refl xs⟩
  beqFields_refl : ∀ fs : List (String × DataVal), DataVal.beq.beqFields fs fs = true
    | [] => rfl
    | (k, v) :: fs => by
      simp only [DataVal.beq.beqFields, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
      exact ⟨DataVal.beq_refl v, beqFields_refl fs⟩

end IxDE.IxonData
