import IxCC.Src.Syntax
import IxCC.Rt.Rc.Classes

/-!
# Flat Value Layouts & SysV x86-64 C-ABI Engine (`IxCC.Shape.FlatLayout`)

Defines pure, D17-structural (zero `HashMap`, zero `partial`) flat POD value layouts
for user-pinned structs, nested structs, and inline fixed-length arrays:
- `FlatAtom`: fixed-width scalar words (`UInt8`/`UInt16`/`UInt32`/`UInt64`) and bounded
  enumeration tags (`1 ≤ n ≤ 2^32`).
- `FlatFieldTy`: scalar atoms, nested flat struct references (`d : Nat`), and inline
  fixed-length arrays (`fixedArr elem len`).
- `computeFlatLayout` & `computeFlatEnv`: deterministic SysV x86-64 C-ABI layout calculator
  (`alignUp`, natural alignments `{1, 2, 4, 8}`, declaration order, tail padding
  `stride = alignUp size align`, fail-closed DAG cycle rejection).
- `validateFlatLayout`: fail-closed checker verifying positive stride, valid alignments,
  field alignment, strict non-overlapping ordering, bounds, and counted-heap cell capacity.
- `flattenLeaves`: recursive leaf flattener producing `(byteOffset, FlatAtom)` pairs for
  direct `[base + off]` loads/stores with zero indirection.
- Flat AoS array geometry: `tagFlatArray = 0x7F06`, `flatCellWords`, `flatCapOfClass`.
-/

set_option autoImplicit false

namespace IxCC.Shape

/-! ## Atoms, Field Types & Layout Records -/

/-- Primitive scalar atom carried in a flat value layout: fixed-width unsigned word
or bounded enumeration tag with `n` constructors (`1 ≤ n ≤ 2^32`). -/
inductive FlatAtom where
  | word (w : Src.Width)
  | enum (ind : Src.CId) (n : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace FlatAtom

/-- Byte size of an atom on SysV x86-64 (`1`, `2`, `4`, or `8`). -/
def bytes : FlatAtom → Nat
  | .word .w8 => 1
  | .word .w16 => 2
  | .word .w32 => 4
  | .word .w64 => 8
  | .enum _ n => if n ≤ 256 then 1 else if n ≤ 65536 then 2 else 4

/-- Natural C-ABI alignment of an atom on SysV x86-64 (equals `bytes`). -/
def align (a : FlatAtom) : Nat := a.bytes

/-- Whether an atom is well-formed (every word width is valid; enums have `1 ≤ n ≤ 2^32`). -/
def valid : FlatAtom → Bool
  | .word _ => true
  | .enum _ n => decide (0 < n) && decide (n ≤ 2 ^ 32)

end FlatAtom

/-- Type of a field inside a flat value layout: scalar atom, nested flat struct index `d`,
or inline fixed-length array of `len` contiguous elements (`0 < len`). -/
inductive FlatFieldTy where
  | atom (a : FlatAtom)
  | nested (d : Nat)
  | fixedArr (elem : FlatFieldTy) (len : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- One laid-out field inside a `FlatLayout`. -/
structure FlatField where
  idx    : Nat
  offset : Nat
  size   : Nat
  align  : Nat
  ty     : FlatFieldTy
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Complete SysV x86-64 C-ABI layout for a POD flat struct. -/
structure FlatLayout where
  fields : List FlatField
  size   : Nat
  align  : Nat
  stride : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Declaration of a candidate flat struct: its ordered list of field types. -/
structure FlatStructDecl where
  fieldTys : List FlatFieldTy
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## Alignment & C-ABI Calculation -/

/-- Valid SysV x86-64 natural scalar/struct alignment: `1`, `2`, `4`, or `8`. -/
def validAlign (a : Nat) : Bool :=
  a == 1 || a == 2 || a == 4 || a == 8

/-- Round `n` up to the next multiple of `a` (returns `n` when `a == 0`). -/
def alignUp (n a : Nat) : Nat :=
  if a == 0 then n else ((n + a - 1) / a) * a

/-- Compute `(byteSize, align)` for a `FlatFieldTy` against resolved nested layouts `env`.
Returns `none` for invalid atoms, unresolved/cyclic nested structs, or zero-length arrays. -/
def fieldTySizeAlign (env : List (Option FlatLayout)) : FlatFieldTy → Option (Nat × Nat)
  | .atom a =>
      if a.valid then some (a.bytes, a.align) else none
  | .nested d =>
      match env[d]? with
      | some (some fl) => some (fl.stride, fl.align)
      | _ => none
  | .fixedArr elem len =>
      if len == 0 then none
      else
        match fieldTySizeAlign env elem with
        | some (sz, al) => some (sz * len, al)
        | none => none

/-- Place declaration-order fields sequentially, inserting natural alignment padding before
each field and tracking running end offset and maximum alignment. -/
def computeFieldsAux (env : List (Option FlatLayout)) :
    Nat → Nat → Nat → List FlatFieldTy → Option (List FlatField × Nat × Nat)
  | _, curOff, maxAl, [] => some ([], curOff, maxAl)
  | idx, curOff, maxAl, ty :: rest =>
      match fieldTySizeAlign env ty with
      | none => none
      | some (sz, al) =>
          let off := alignUp curOff al
          match computeFieldsAux env (idx + 1) (off + sz) (max maxAl al) rest with
          | none => none
          | some (fs, endOff, finalAl) =>
              some ({ idx, offset := off, size := sz, align := al, ty } :: fs, endOff, finalAl)

/-- Deterministic SysV x86-64 C-ABI layout calculator for one POD struct given previously
resolved nested layouts `env`. Rejects empty structs, unresolved/invalid field types, and
layouts exceeding the counted-heap cell limit `1 + (stride + 7) / 8 ≤ Rt.Rc.maxCellWords`. -/
def computeFlatLayout (env : List (Option FlatLayout)) (fieldTys : List FlatFieldTy) :
    Option FlatLayout :=
  if fieldTys.isEmpty then none
  else
    match computeFieldsAux env 0 0 1 fieldTys with
    | none => none
    | some (fields, size, align) =>
        let stride := alignUp size align
        if decide (0 < stride) && validAlign align &&
            decide (1 + (stride + 7) / 8 ≤ Rt.Rc.maxCellWords) then
          some { fields, size, align, stride }
        else none

/-- One monotone bottom-up resolution pass over `datas`: preserves already-resolved layouts
and resolves any remaining struct whose nested dependencies are all present in `env`. -/
def resolveEnvStep (datas : List FlatStructDecl) (env : List (Option FlatLayout)) :
    List (Option FlatLayout) :=
  (List.range datas.length).map fun i =>
    match env[i]? with
    | some (some fl) => some fl
    | _ =>
        match datas[i]? with
        | some decl => computeFlatLayout env decl.fieldTys
        | none => none

/-- Structural-recursion bottom-up DAG resolver for `datas`. -/
def resolveEnvAux (datas : List FlatStructDecl) :
    Nat → List (Option FlatLayout) → List (Option FlatLayout)
  | 0, env => env
  | fuel + 1, env => resolveEnvAux datas fuel (resolveEnvStep datas env)

/-- Compute SysV x86-64 flat layouts for all acyclic POD structs in `datas`.
Any cyclic struct fails closed as `none`. -/
def computeFlatEnv (datas : List FlatStructDecl) : List (Option FlatLayout) :=
  resolveEnvAux datas datas.length (List.replicate datas.length none)

/-! ## Fail-Closed Layout Validator -/

/-- Validate a declaration-order field list against `env`, `structSize`, and `structAl`. -/
def validateFields (env : List (Option FlatLayout)) (structSize structAl : Nat) :
    Nat → Nat → List FlatField → Bool
  | _, _, [] => true
  | expectedIdx, prevEnd, f :: rest =>
      f.idx == expectedIdx &&
      validAlign f.align &&
      decide (0 < f.size) &&
      f.size % f.align == 0 &&
      f.offset % f.align == 0 &&
      decide (prevEnd ≤ f.offset) &&
      decide (f.offset + f.size ≤ structSize) &&
      decide (f.align ≤ structAl) &&
      (fieldTySizeAlign env f.ty == some (f.size, f.align)) &&
      validateFields env structSize structAl (expectedIdx + 1) (f.offset + f.size) rest

/-- Fail-closed validator for a single `FlatLayout` against `env`:
checks non-empty POD fields, valid alignment `∈ {1, 2, 4, 8}`, positive stride with exact
tail padding `alignUp size align`, counted-heap cell fit `1 + (stride + 7) / 8 ≤ maxCellWords`,
and per-field alignment, type match, bounds, and strict non-overlapping ordering. -/
def validateFlatLayout (env : List (Option FlatLayout)) (fl : FlatLayout) : Bool :=
  !fl.fields.isEmpty &&
  validAlign fl.align &&
  decide (0 < fl.size) &&
  decide (fl.size ≤ fl.stride) &&
  fl.stride == alignUp fl.size fl.align &&
  decide (1 + (fl.stride + 7) / 8 ≤ Rt.Rc.maxCellWords) &&
  validateFields env fl.size fl.align 0 0 fl.fields

/-- Check that every field type is acyclic within `fuel` nested struct hops in `env`. -/
def acyclicFieldTy (env : List (Option FlatLayout)) : Nat → FlatFieldTy → Bool
  | _, .atom a => a.valid
  | 0, .nested _ => false
  | fuel + 1, .nested d =>
      match env[d]? with
      | some (some fl) => fl.fields.all fun f => acyclicFieldTy env fuel f.ty
      | _ => false
  | fuel, .fixedArr elem len =>
      len != 0 && acyclicFieldTy env fuel elem

/-- Fail-closed validation of a layout including explicit acyclic-DAG verification (`fuel`). -/
def validateFlatLayoutAcyclic (env : List (Option FlatLayout)) (fl : FlatLayout)
    (fuel : Nat := env.length) : Bool :=
  validateFlatLayout env fl && fl.fields.all fun f => acyclicFieldTy env fuel f.ty

/-! ## Recursive Leaf Flattener (`flattenLeaves`) -/

/-- Repeat `elemFn` `k` times starting at `curOff`, advancing by `elemSz` bytes per element. -/
def flattenRepeat (elemFn : Nat → List (Nat × FlatAtom)) (elemSz : Nat) :
    Nat → Nat → List (Nat × FlatAtom)
  | 0, _ => []
  | k + 1, curOff => elemFn curOff ++ flattenRepeat elemFn elemSz k (curOff + elemSz)

/-- Structural recursion helper flattening one `FlatFieldTy` at `baseOff`, delegating nested
struct indices to `recNested`. -/
def flattenFieldTyAux (env : List (Option FlatLayout))
    (recNested : Nat → Nat → List (Nat × FlatAtom)) :
    Nat → FlatFieldTy → List (Nat × FlatAtom)
  | baseOff, .atom a => [(baseOff, a)]
  | baseOff, .nested d => recNested baseOff d
  | baseOff, .fixedArr elem len =>
      match fieldTySizeAlign env elem with
      | some (elemSz, _) =>
          flattenRepeat (fun off => flattenFieldTyAux env recNested off elem) elemSz len baseOff
      | none => []

/-- Fuel-bounded recursive flattener over a field list (decrements `fuel` on nested structs). -/
def flattenFieldsFuel (env : List (Option FlatLayout)) :
    Nat → Nat → List FlatField → List (Nat × FlatAtom)
  | 0, _, _ => []
  | fuel + 1, baseOff, fields =>
      fields.flatMap fun f =>
        flattenFieldTyAux env
          (fun off d =>
            match env[d]? with
            | some (some fl) => flattenFieldsFuel env fuel off fl.fields
            | _ => [])
          (baseOff + f.offset) f.ty

/-- Flatten all scalar leaves of `fl` placed at `baseOff` into `(byteOffset, FlatAtom)` pairs
in strictly ascending byte-offset order for direct `[base + off]` loads/stores. -/
def flattenLeaves (env : List (Option FlatLayout)) (fl : FlatLayout)
    (baseOff : Nat := 0) : List (Nat × FlatAtom) :=
  flattenFieldsFuel env (env.length + 1) baseOff fl.fields

/-! ## Flat AoS Array Geometry (`tagFlatArray = 0x7F06`) -/

/-- Counted-heap header tag for flat array-of-structs leaf cells (3-word header + packed payload). -/
def tagFlatArray : Nat := 0x7F06

/-- Total cell words (`3` header words + `ceil(stride * cap / 8)` payload words) for a flat
AoS array holding `cap` elements of `stride` bytes each. -/
def flatCellWords (stride cap : Nat) : Nat :=
  3 + (stride * cap + 7) / 8

/-- Maximum number of `stride`-byte elements fitting in a flat AoS cell of size class `cls`. -/
def flatCapOfClass (stride cls : Nat) : Nat :=
  (8 * (Rt.Rc.classWords cls - 3)) / stride

end IxCC.Shape
