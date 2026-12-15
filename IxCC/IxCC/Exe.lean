import IxCC.X86.Exe.ValidateK
import IxCC.X86.Exe.Machine
import IxCC.X86.Exe.Bytes
import IxCC.CompileClaim

/-!
# Standalone executables of compiled roots

`Exe.build` turns a compiled artifact into a static Linux x86-64 executable
that runs its first root (the object's entry symbol) on decimal arguments
and prints the result (`X86.Exe.writeCheckedK`, `writeChecked` in
kernel-evaluable style; the shell's behaviour is in `X86/Exe/Code.lean`,
the layout and the driver contract it keeps in `X86/Exe/Layout.lean`, the
file in `X86/Exe/Write.lean`).

**The fragment executables run.** A root whose parameters are all `Nat` and
at most five (`CompileClaim.rootParamsAllNat`, the claims' own test), level
monomorphic, whose result is a `Nat` or a constructor without fields of an
inductive whose constructors all have none, `Bool` among them
(`CompileClaim.isImmortalViewType`: the shapes the shell renders, as `n` and
`#k`), on any of the three policies. Refused, each with its own code:

* `exe.params`: a parameter that is not a `Nat` (a proof, an `Empty`, a
  structure), or a level-polymorphic root;
* `exe.result`: a result the shell cannot render: a constructor tree (the
  plain-RC route's results), or a type with no readback type;
* `exe.layout`: a stack or region outside the driver contract;
* `exe.write`: the writer or its check refused (it should not).

The native suites' test executables (`IxCCTests.Exe.TestShell`) also run
roots outside this fragment: constructor-tree results (the host reads them
back), roots whose parameters are not `Nat` (it passes any word), fewer
arguments than parameters (it passes zero), several roots of one object, one input line
after another in one process (with a fresh `cx_init` for each), regions
under 4 KiB (`cx_init` refuses them), timing and a dump of the object area.

**Numeric state machines** (`buildMachine`, `--exe FILE --machine`): the
first root is a step `Nat → Nat → Nat` of a state and an event whose result
packs the next state and a request (`IxCC/Exe/Machine.lean`), run by the
generic shell of `IxCC/X86/Exe/Machine.lean`, which parses and renders
nothing. Refused: `exe.machine` (a first root of another shape),
`exe.layout`, `exe.write`.
-/

namespace IxCC.Exe

open IxCC.Recheck

def err (code message : String) : Err := { stage := .exe, code, message }

/-- The root an executable of `a` runs, and how its result is rendered. -/
def fragment (a : Artifact) : Except Err (Root × X86.Exe.ResultKind) := do
  let some root := a.roots.head? | throw (err "exe.root" "the program has no root")
  unless root.params ≤ maxParams do
    throw (err "exe.params" s!"root {root.name} takes {root.params} parameters; an executable passes at most {maxParams}")
  unless CompileClaim.rootParamsAllNat a.src root do
    throw (err "exe.params" s!"root {root.name} has a parameter that is not a Nat or is level-polymorphic; \
      an executable passes decimal natural numbers")
  match root.ty with
  | some (_, .nat) => pure (root, .nat)
  | some (sig, .ind i) =>
    if CompileClaim.isImmortalViewType sig (.ind i) then
      pure (root, .enum ((sig.inds[i]?.map List.length).getD 0))
    else throw (err "exe.result" s!"root {root.name} returns constructors with fields; an executable \
      renders a Nat or a constructor without fields")
  | some (_, .arr _) => throw (err "exe.result" s!"root {root.name} returns an array; an executable \
      renders a Nat or a constructor without fields")
  | none => throw (err "exe.result" s!"root {root.name} has no readback type")

/-- The writer's input for `a`'s first root with `layout`. -/
def input (a : Artifact) (layout : X86.Exe.Layout := {}) : Except Err X86.Exe.Input := do
  let (root, result) ← fragment a
  unless layout.check do throw (err "exe.layout" X86.Exe.Error.layout.render)
  pure { object := a.object, root := root.symbol, arity := root.params, result, layout }

/-- Build and check the executable of `a`'s first root with `layout`. -/
def build (a : Artifact) (layout : X86.Exe.Layout := {}) :
    Except Err ((i : X86.Exe.Input) × X86.Exe.Certified i) := do
  let i ← input a layout
  match X86.Exe.writeCheckedK i with
  | .ok c => pure ⟨i, c⟩
  | .error e => throw (err "exe.write" e.render)

/-- Build and check the executable of a plain-RC artifact's first root with `layout`: `build` on
its projection (`RcReplay.Artifact.toRecheckArtifact`), which keeps the artifact's source, roots
and object, the only fields `build` reads. -/
def buildRc (c : RcReplay.Cert) (a : RcReplay.Artifact) (layout : X86.Exe.Layout := {}) :
    Except Err ((i : X86.Exe.Input) × X86.Exe.Certified i) := do
  build (← a.toRecheckArtifact c) layout


/-! ## Numeric state machines (`--machine`) -/

/-- The first source root's declared parameter count is two: every call of a
machine's step is then one the per-call theorems cover (`Front.Covered`). -/
def declaredTwo (src : Src.Program) : Bool :=
  match src.roots[0]? with
  | some (_, c) => Recheck.declaredParams src c == some 2
  | none => false

/-- The root a machine executable runs: the first, of exactly two `Nat`
parameters (a state and an event; declared and at Cfg) and a `Nat` result
(the next state and a request, `IxCC/Exe/Machine.lean`); else
`exe.machine`. -/
def machine (a : Artifact) : Except Err Root := do
  let some root := a.roots.head? | throw (err "exe.root" "the program has no root")
  unless root.params == 2 && CompileClaim.rootParamsAllNat a.src root && declaredTwo a.src do
    throw (err "exe.machine" s!"root {root.name} is not a numeric state machine: its step takes two Nat \
      parameters, a state and an event")
  match root.ty with
  | some (_, .nat) => pure root
  | _ => throw (err "exe.machine" s!"root {root.name} is not a numeric state machine: its step returns a Nat, \
      the next state and a request")

/-- Build and check the machine executable of `a`'s first root with layout `L`. -/
def buildMachine (a : Artifact) (L : X86.Exe.Machine.Layout := {}) :
    Except Err ((root : Root) × X86.Exe.Machine.Certified L root.symbol a.object) := do
  let root ← machine a
  unless L.check do throw (err "exe.layout" X86.Exe.Error.layout.render)
  match X86.Exe.Machine.writeChecked L root.symbol a.object with
  | .ok c => pure ⟨root, c⟩
  | .error e => throw (err "exe.write" e.render)

/-! ## Standard-input roots (`--stdin`)

A root `ByteArray → R` whose argument is the whole of standard input, run by the
shell of `X86/Exe/Bytes.lean`. The parameter's type is recognised by its shape in
the program (no name is read): an inductive with no levels, parameters or indices
and one constructor of one field, of type `A U`, where `U` is the pinned `UInt8`
(the type of the pinned 8-bit word constructor) and `A` an inductive of one
parameter and one constructor of one field, of type `L α` with `L` an inductive
of one parameter and two constructors, of no field and of two. That is the shape
of `ByteArray`, `Array` and `List`; on the certified route the argument erases to
its `List UInt8`, the shape the shell builds (`X86.Exe.Bytes.layList`). **This is
a fragment filter, not yet a premise of a theorem**: the theorem relating the
executable to the source over byte inputs is lane L6's step 5. -/

/-- The inductive a constructor builds. -/
private def ctorInd? (src : Src.Program) (k : Src.CId) : Option Src.CId :=
  match src.decl? k with
  | some (.ctor _ _ ind _ _ _ _) => some ind
  | _ => none

/-- `UInt8`: the type the pinned 8-bit word constructor builds. -/
def uint8Type? (src : Src.Program) : Option Src.CId :=
  (src.known.wordCtors.lookup .w8).bind (ctorInd? src)

/-- The constructors of inductive `c` when it has `params` parameters, no
indices and no levels beyond `lvls`. -/
private def ctorsOf? (src : Src.Program) (c : Src.CId) (params : Nat) : Option (List Src.CId) :=
  match src.decl? c with
  | some (.induct _ _ ps 0 _ ctors) => if ps == params then some ctors else none
  | _ => none

/-- The field count of constructor `k` of `c`. -/
private def fieldsOf? (src : Src.Program) (c k : Src.CId) : Option Nat :=
  match src.decl? k with
  | some (.ctor _ _ ind _ _ fields _) => if ind == c then some fields else none
  | _ => none

/-- The constant IDs of the `ByteArray → Array → List → UInt8` tower recognised
structurally on a standard-input root's parameter type. -/
structure ByteArrayIds where
  baInd : Src.CId
  baMk : Src.CId
  arrInd : Src.CId
  arrMk : Src.CId
  listInd : Src.CId
  listNil : Src.CId
  listCons : Src.CId
  u8Ind : Src.CId
  deriving DecidableEq, Repr

/-- `L` has the shape of `List`: one parameter, two constructors, of no field and of two. -/
private def listIds? (src : Src.Program) (l : Src.CId) : Option (Src.CId × Src.CId) :=
  match ctorsOf? src l 1 with
  | some [nil, cons] =>
    if fieldsOf? src l nil == some 0 && fieldsOf? src l cons == some 2 then
      some (nil, cons)
    else none
  | _ => none

/-- `A` has the shape of `Array`: one parameter, one constructor of one field
`L α` with `L` list-shaped. -/
private def arrayIds? (src : Src.Program) (a : Src.CId) : Option (Src.CId × Src.CId × Src.CId × Src.CId) :=
  match ctorsOf? src a 1 with
  | some [mk] =>
    if fieldsOf? src a mk == some 1 then
      match src.decl? mk with
      | some d =>
        match d.type with
        | .pi _ _ (.pi _ (.app (.const l _) (.var 0) _ _) _) =>
          (listIds? src l).map fun (nil, cons) => (mk, l, nil, cons)
        | _ => none
      | none => none
    else none
  | _ => none

/-- Extract the structural `ByteArray` constant IDs from `dom` when `dom` has the
shape of `ByteArray` (`ByteArray.mk (Array.mk (List UInt8))`). -/
def byteArrayIds? (src : Src.Program) (dom : Src.Term) : Option ByteArrayIds :=
  match dom, uint8Type? src with
  | .const c [], some u8 =>
    match ctorsOf? src c 0, src.decl? c with
    | some [mk], some d =>
      if d.lvls == 0 && fieldsOf? src c mk == some 1 then
        match src.decl? mk with
        | some dk =>
          match dk.type with
          | .pi _ (.app (.const a _) (.const u []) _ _) (.const c' []) =>
            if u == u8 && c' == c then
              (arrayIds? src a).map fun (arrMk, listInd, listNil, listCons) =>
                { baInd := c, baMk := mk, arrInd := a, arrMk, listInd, listNil, listCons, u8Ind := u8 }
            else none
          | _ => none
        | none => none
      else none
    | _, _ => none
  | _, _ => none

/-- `dom` has the shape of `ByteArray` (see the section note). -/
def isByteArrayType (src : Src.Program) (dom : Src.Term) : Bool :=
  (byteArrayIds? src dom).isSome

/-- Extract the structural `ByteArray` constant IDs of a standard-input root:
monomorphic, exactly one declared parameter of `ByteArray` shape, and one Cfg parameter. -/
def rootByteArrayIds? (src : Src.Program) (root : Root) : Option ByteArrayIds :=
  if root.params == 1 then
    match src.decl? root.const with
    | some d =>
      if d.lvls == 0 then
        match d.type.pis.1 with
        | [(_, dom)] => byteArrayIds? src dom
        | _ => none
      else none
    | none => none
  else none

/-- The root declaration is monomorphic with exactly one parameter, of the shape of
`ByteArray`, and one parameter at Cfg. -/
def rootParamByteArray (src : Src.Program) (root : Root) : Bool :=
  (rootByteArrayIds? src root).isSome

/-- Check that `a`'s erasure input and runtime constructor table give the `ByteArray`
tower the exact runtime representation `X86.Exe.Bytes.layList` constructs:
* `UInt8`, `ByteArray`, and `Array` unbox at field 0 (`wordUnboxAtB .w8`, `unboxesAt0B`);
* `List` does not unbox, its `nil`/`cons` are unaliased, and `cons` keeps both fields;
* `List.nil` is tag 0 (arity 0, fieldless, non-Nat) and `List.cons` is tag 1 (arity 2,
  boxed, non-Nat) in `a.cfg.ctors`. -/
def byteListLayoutOk (a : Artifact) (ids : ByteArrayIds) : Bool :=
  let I := Lam.Erase.Input.ofProgram a.src a.checked
  let T := Rt.Lower.tables a.cfg
  I.wordUnboxAtB .w8 &&
  I.unboxesAt0B ids.baMk 1 &&
  I.unboxesAt0B ids.arrMk 1 &&
  (I.unbox? ids.listInd []).isNone &&
  I.alias ids.listNil == ids.listNil &&
  I.alias ids.listCons == ids.listCons &&
  I.kept ids.listCons [] 0 &&
  I.kept ids.listCons [] 1 &&
  (I.known.arrayMk != some ids.listNil) &&
  (I.known.arrayMk != some ids.listCons) &&
  match a.src.decl? ids.listNil, a.src.decl? ids.listCons with
  | some (.ctor _ _ indN _ _ 0 _), some (.ctor _ _ indC _ _ 2 _) =>
    indN == ids.listInd && indC == ids.listInd &&
    match Fir.CtorInfo.ofKey a.cfg.ctors (.src ids.listNil),
          Fir.CtorInfo.ofKey a.cfg.ctors (.src ids.listCons) with
    | some nilInfo, some consInfo =>
      nilInfo.tag == 0 && nilInfo.arity == 0 && nilInfo.fieldless &&
      !Rt.Lower.isNatKey T (.src ids.listNil) &&
      consInfo.tag == 1 && consInfo.arity == 2 && !consInfo.fieldless &&
      !Rt.Lower.isNatKey T (.src ids.listCons)
    | _, _ => false
  | _, _ => false

/-- The root a standard-input executable runs, and how its result is rendered:
the first, a `ByteArray` root (`rootByteArrayIds?`) whose runtime layout matches
`X86.Exe.Bytes.layList` (`byteListLayoutOk`) and whose result `--exe` renders
(a `Nat` or a constructor without fields). -/
def fragmentBytes (a : Artifact) : Except Err (Root × X86.Exe.ResultKind) := do
  let some root := a.roots.head? | throw (err "exe.root" "the program has no root")
  let some ids := rootByteArrayIds? a.src root |
    throw (err "exe.params" s!"root {root.name} does not take exactly one ByteArray; \
      a standard-input executable passes standard input as one ByteArray")
  unless byteListLayoutOk a ids do
    throw (err "exe.params" s!"root {root.name}'s ByteArray representation does not match \
      the standard-input list layout (unboxed ByteArray/Array/UInt8 over List.nil/List.cons)")
  match root.ty with
  | some (_, .nat) => pure (root, .nat)
  | some (sig, .ind i) =>
    if CompileClaim.isImmortalViewType sig (.ind i) then
      pure (root, .enum ((sig.inds[i]?.map List.length).getD 0))
    else throw (err "exe.result" s!"root {root.name} returns constructors with fields; an executable \
      renders a Nat or a constructor without fields")
  | some (_, .arr _) => throw (err "exe.result" s!"root {root.name} returns an array; an executable \
      renders a Nat or a constructor without fields")
  | none => throw (err "exe.result" s!"root {root.name} has no readback type")

/-- Build and check the standard-input executable of `a`'s first root with
`layout`. -/
def buildBytes (a : Artifact) (layout : X86.Exe.Layout := {}) :
    Except Err ((i : X86.Exe.Input) × X86.Exe.Bytes.Certified i) := do
  let (root, result) ← fragmentBytes a
  unless layout.check do throw (err "exe.layout" X86.Exe.Error.layout.render)
  let i : X86.Exe.Input := { object := a.object, root := root.symbol, arity := 1, result, layout }
  match X86.Exe.Bytes.writeChecked i with
  | .ok c => pure ⟨i, c⟩
  | .error e => throw (err "exe.write" e.render)

/-- Check that `a`'s erasure input gives the `ByteArray` tower the native-array runtime
representation (`I.hasArray = true`, `Array` erased to `Lam.Val.con .arr`, `ByteArray` and
`UInt8` unboxed at field 0, and `Array.mk`/`List.nil`/`List.cons` pinned to `ids`). -/
def byteArrLayoutOk (a : Artifact) (ids : ByteArrayIds) : Bool :=
  let I := Lam.Erase.Input.ofProgram a.src a.checked
  I.hasArray &&
  I.arrayPinsOkB &&
  I.wordUnboxAtB .w8 &&
  I.unboxesAt0B ids.baMk 1 &&
  I.known.arrayMk == some ids.arrMk &&
  I.known.listNil == some ids.listNil &&
  I.known.listCons == some ids.listCons

/-- Standard-input fragment check for native-array (`I.hasArray = true`) plain-RC executables. -/
def fragmentBytesArr (a : Artifact) : Except Err (Root × X86.Exe.ResultKind) := do
  let some root := a.roots.head? | throw (err "exe.root" "the program has no root")
  let some ids := rootByteArrayIds? a.src root |
    throw (err "exe.params" s!"root {root.name} does not take exactly one ByteArray; \
      a standard-input executable passes standard input as one ByteArray")
  unless byteArrLayoutOk a ids do
    throw (err "exe.params" s!"root {root.name}'s ByteArray representation does not match \
      the native-array standard-input layout (hasArray + arrayPinsOk + unboxed ByteArray/UInt8)")
  match root.ty with
  | some (_, .nat) => pure (root, .nat)
  | some (sig, .ind i) =>
    if CompileClaim.isImmortalViewType sig (.ind i) then
      pure (root, .enum ((sig.inds[i]?.map List.length).getD 0))
    else throw (err "exe.result" s!"root {root.name} returns constructors with fields; an executable \
      renders a Nat or a constructor without fields")
  | some (_, .arr _) => throw (err "exe.result" s!"root {root.name} returns an array; an executable \
      renders a Nat or a constructor without fields")
  | none => throw (err "exe.result" s!"root {root.name} has no readback type")

/-- Build and check a native-array (`I.hasArray = true`) standard-input executable. -/
def buildBytesArr (a : Artifact) (layout : X86.Exe.Layout := {}) :
    Except Err ((i : X86.Exe.Input) × X86.Exe.Bytes.Certified i) := do
  let (root, result) ← fragmentBytesArr a
  unless layout.check do throw (err "exe.layout" X86.Exe.Error.layout.render)
  let i : X86.Exe.Input := { object := a.object, root := root.symbol, arity := 1, result, layout }
  match X86.Exe.Bytes.writeChecked i with
  | .ok c => pure ⟨i, c⟩
  | .error e => throw (err "exe.write" e.render)

/-- Build and check the standard-input executable of `a`'s first root with `layout`,
choosing `buildBytesArr` when `allowArr && a.fir.hasArrPrim` (native-array `ByteArray`
layout on plain-RC) and `buildBytes` otherwise (cons-list `ByteArray` layout). -/
def buildBytesFor (a : Artifact) (layout : X86.Exe.Layout := {}) (allowArr : Bool := true) :
    Except Err ((i : X86.Exe.Input) × X86.Exe.Bytes.Certified i) :=
  if allowArr && a.fir.hasArrPrim then buildBytesArr a layout else buildBytes a layout

end IxCC.Exe
