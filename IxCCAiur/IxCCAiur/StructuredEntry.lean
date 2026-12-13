import IxCCAiur.TypedLower

/-! # Structured inputs for a typed compiler entry

The layout describes a monomorphic byte list with an inline byte and a heap pointer to the tail.
Constructor names and indices come from the lowered program. The root may mix byte lists with
bounded unsigned scalars in any order.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StructuredEntry

open IxCC.Fir (Program CtorInfo)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open Lower (natLimit ctorNameOf)
open TypedRep (Features scanFeatures repOf dataIsPtr dataFieldNeedsPtr)

/-- The inferred exclusive bound is one greater than the literal. It covers every UInt32
while preserving a single scalar field in programs using native UInt32 operations. -/
def u32FieldSeed : Fir.Arg := .lit (.nat (2 ^ 32))

theorem u32FieldSeed_rep (P : Program) (cert : ShapeCert) (feat : Features)
    (sig : Fir.Shape.FunShapes) :
    repOf P cert feat (Fir.Shape.argShape sig u32FieldSeed) = .nat (2 ^ 32 + 1) := by
  change (if feat.usesW32 && false then TypedRep.Rep.w32 else
    if feat.usesW64 && false then TypedRep.Rep.w64 else TypedRep.Rep.nat (2 ^ 32 + 1)) = _
  simp

/-- Recognize a monomorphic source signature with named, relevant arguments and a named result.
FIR erasure can give roots with different source types the same executable arity. -/
def matchesSignature (result : Src.CId) : List Src.CId → Src.Term → Bool
  | [], .const cid [] => cid == result
  | expected :: rest, .pi binder (.const cid []) cod =>
    !binder.rel.alwaysIrr && cid == expected && matchesSignature result rest cod
  | _, _ => false

/-- Infer shapes from a caller that constructs the structured inputs, then recheck the result
on the original program after discarding the caller's signature. `widenAfter` is the round from
which growing `Nat` bounds are widened (`ShapeInfer.Config.widenAfter`). -/
def inferWithSeed (src : Src.Program) (P : Program) (seed : Fir.Fun)
    (widenAfter : Nat := ({} : Fir.ShapeInfer.Config).widenAfter) :
    Except String (ShapeCert × String) := do
  let fresh := P.funList.foldl (fun m (fid, _) => max m (fid + 1)) P.size
  let aug := { P with funs := P.funs.insert fresh seed, size := fresh + 1, exports := [fresh] }
  let (cert, ok, diag) := PolyShapeInfer.runPolyWithDiag aug
    { TypedRep.shapeInferConfig src with widenAfter }
    (PolyShapeInfer.isPolyIndOfSrc src) (PolyShapeInfer.ctorSelfRecFieldsOfSrc src)
  let funs := P.funList.foldl (init := (.leaf : Src.NatMap Fir.Shape.FunShapes)) fun fs (i, _) =>
    match cert.funs.get? i with
    | some sig => fs.insert i sig
    | none => fs
  let clean := { cert with funs }
  unless ok && Fir.Shape.check P clean do
    throw s!"structured entry: inferred shapes failed the original FIR check ({diag})"
  return (clean, diag)

/-- Lowered `DataDecl` descriptor for a monomorphic byte list (`nil | cons(byte, &D<id>)`). -/
structure ByteListLayout where
  dataId : Nat
  idxNil : Nat
  idxCons : Nat
  nilCtor : String
  consCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Shape predicate for a byte (`< 256`) stored as an inline `.field` (either `.word .w8`,
`.nat`, or `.natLt b` with `256 ≤ b`). -/
def byteShapeOk (P : Program) (cert : ShapeCert) (feat : Features) (sh : Shape) : Bool :=
  match sh with
  | .word .w8 => decide (repOf P cert feat sh = .w8)
  | .nat => decide (repOf P cert feat sh = .nat natLimit)
  | .natLt b => decide (256 ≤ b ∧ repOf P cert feat sh = .nat b)
  | _ => false

/-- Shape predicate pinning `sh = .data d` with `repOf P cert feat sh = .data d`. -/
def dataShapeOk (P : Program) (cert : ShapeCert) (feat : Features) (d : Nat) (sh : Shape) : Bool :=
  decide (sh = .data d ∧ repOf P cert feat sh = .data d)

/-- Look up constructor `idx` in `P.ctors`, verify its arity and lowered `ctorNameOf`,
and extract its field shape list `fl` from `D.ctors`. -/
def ctorFieldsAt? (P : Program) (D : DataDecl CtorKey) (idx : Nat) (ctorName : String)
    (arity : Nat) : Option (List Shape) :=
  match P.ctors[idx]? with
  | none => none
  | some entry =>
    if entry.arity == arity && ctorNameOf idx entry.key == ctorName then
      match D.ctors.find? (fun p => p.1 == entry.key) with
      | some (_, fl) => if fl.length == arity then some fl else none
      | none => none
    else none

/-- Check `desc` matches `(P, cert, feat)`. -/
def checkByteListDesc (P : Program) (cert : ShapeCert) (feat : Features)
    (d : ByteListLayout) : Bool :=
  match cert.data? d.dataId with
  | none => false
  | some D =>
    (dataIsPtr P cert feat d.dataId == false) &&
    (dataFieldNeedsPtr P cert feat d.dataId (.data d.dataId) == true) &&
    match ctorFieldsAt? P D d.idxNil d.nilCtor 0,
          ctorFieldsAt? P D d.idxCons d.consCtor 2 with
    | some [], some [shHead, shTail] =>
      byteShapeOk P cert feat shHead &&
      dataShapeOk P cert feat d.dataId shTail
    | _, _ => false

/-- Build `Fir.CtorInfo` for constructor table index `idx` in `P`. -/
def ctorInfoAt (P : Program) (idx : Nat) : CtorInfo :=
  match P.ctors[idx]? with
  | some entry =>
    { key := entry.key, tag := entry.tag, nobj := entry.arity,
      fieldKinds := List.replicate entry.arity .shared }
  | none => default

/-- Encode `List UInt8` into `Fir.Val` at `desc`. -/
def encodeBytes (P : Program) (desc : ByteListLayout) : List UInt8 → Fir.Val
  | [] => .ctor (ctorInfoAt P desc.idxNil) []
  | b :: bs => .ctor (ctorInfoAt P desc.idxCons)
      [.lit (.nat b.toNat), encodeBytes P desc bs]


/-- A structured byte list or an unsigned scalar fitting in one Aiur field. -/
inductive Input where
  | bytes (layout : ByteListLayout) (value : List UInt8)
  | scalar (bound value : Nat)
  deriving Repr

def Input.shape : Input → Shape
  | .bytes d _ => .data d.dataId
  | .scalar b _ => .natLt b

def Input.encode (P : Program) : Input → Fir.Val
  | .bytes d bs => encodeBytes P d bs
  | .scalar _ v => .lit (.nat v)

def Input.check (P : Program) (cert : ShapeCert) (feat : Features) : Input → Bool
  | .bytes d _ => checkByteListDesc P cert feat d &&
      decide (repOf P cert feat (.data d.dataId) = .data d.dataId)
  | .scalar b v => decide (v < min b natLimit ∧ repOf P cert feat (.natLt b) = .nat b)

/-- Both the function signature and its parameter variables must have the given shapes. -/
def checkInputs (P : Program) (cert : ShapeCert) (f : Fir.FunId) (xs : List Input) : Bool :=
  match P.fun? f with
  | none => false
  | some fd =>
    let sig := xs.map Input.shape
    decide ((cert.fn f).params = sig ∧
      (fd.params.map fun p => (cert.fn f).var p.1) = sig) &&
      xs.all (Input.check P cert (scanFeatures P))

/-- Structured functions are called by their typed ABI inside Aiur. Omitting the
flat-field export wrappers preserves the original function IDs and bodies. -/
def functionsOnly (P : Program) : Program := { P with exports := [] }

/-- Lower the selected export as a typed Aiur function. A caller may supply decoded
byte lists on its heap; a public field-only wrapper can call this function after
reading and checking its inputs. -/
def lowerRoot (P : Program) (cert : ShapeCert) (entry : Nat)
    (sched : Schedule.CircuitSchedule := {}) : Except String (Fir.FunId × TypedLower.LoweredProgram) := do
  let some f := P.exports[entry]? | throw s!"missing structured export {entry}"
  unless f < P.size && (P.fun? f).isSome do
    throw s!"structured export {entry} refers to missing function {f}"
  let lp ← TypedLower.lowerProgram (functionsOnly P) cert sched
  return (f, lp)

/-- A successful selection identifies the original export and the precise typed program. -/
theorem lowerRoot_spec {P : Program} {cert : ShapeCert} {entry : Nat} {sched : Schedule.CircuitSchedule}
    {f : Fir.FunId} {lp : TypedLower.LoweredProgram} (h : lowerRoot P cert entry sched = .ok (f, lp)) :
    P.exports[entry]? = some f ∧ f < P.size ∧
      TypedLower.lowerProgram (functionsOnly P) cert sched = .ok lp := by
  unfold lowerRoot at h
  cases he : P.exports[entry]? with
  | none => simp [he, throw] at h
  | some g =>
    by_cases hg : g < P.size ∧ (P.fun? g).isSome = true
    · obtain ⟨hlt, hsome⟩ := hg
      cases hl : TypedLower.lowerProgram (functionsOnly P) cert sched with
      | error msg => simp [he, hlt, hsome, hl, bind, Except.bind] at h
      | ok p =>
        simp [he, hlt, hsome, hl, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, hlt, rfl⟩
    · have hbad : (decide (g < P.size) && (P.fun? g).isSome) = false := by
        simpa using hg
      simp [he, hbad, throw, bind, Except.bind] at h

end IxCC.AiurBackend.StructuredEntry
