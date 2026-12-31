import IxCCAiur.ParamsEntryDefs
import IxCCAiur.StructuredEntry
import IxCC.Src.AutoHints

/-! # Checked layouts for the IxVM parameter record and public digest

A temporary FIR caller supplies examples of each constructor. Only certificates accepted by the
shape checker on the original program can reach lowering. The public reader has sixteen field
arguments and enforces the UInt32 range of each before invoking its structured target.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.ParamsEntryShape

open Lower (Fn Ty funName entryName)
open ParamsEntry (ParamsDesc)

/-- The root takes a structured parameter followed by every public word. -/
private def validRootArity (arity : Nat) : Bool :=
  arity == ParamsEntry.paramsEntryParamNames.length + 1

#guard validRootArity 17
#guard !validRootArity 9

private def paramsSeedWithNames? (named : Std.HashMap String Ixon.Address) (src : Src.Program)
    (P : Fir.Program) (root : Fir.FunId) : Option Fir.Fun := do
  let lookupCi (nm : String) (arity : Nat) : Option Fir.CtorInfo := do
    let addr ← named[nm]?
    let cid ← src.lookup addr
    let ci ← Fir.CtorInfo.ofKey P.ctors (.src cid)
    if ci.arity == arity then some ci else none
  let ciByteNil  ← lookupCi "IxCCAiur.IxVM.Wire.ByteList.nil" 0
  let ciByteCons ← lookupCi "IxCCAiur.IxVM.Wire.ByteList.cons" 2
  let ciDigestMk ← lookupCi "IxCCAiur.IxVM.Wire.DigestWords.mk" 8
  let ciListNil  ← lookupCi "List.nil" 0
  let ciListCons ← lookupCi "List.cons" 2
  let ciProdMk   ← lookupCi "Prod.mk" 2
  let ciParamsMk ← lookupCi "IxCCAiur.IxVM.VerifyParams.mk" 7
  let fdRoot ← P.fun? root
  unless validRootArity fdRoot.params.length do none
  let .const rootCid _ := fdRoot.key | none
  let .src ctorCid := ciParamsMk.key | none
  let some (.ctor _ _ paramsCid ..) := src.decl? ctorCid | none
  let natCid ← src.known.nat
  let decl ← src.decl? rootCid
  unless StructuredEntry.matchesSignature natCid (paramsCid :: List.replicate 16 natCid) decl.type do none
  let seedBody : Fir.Code :=
    .bind 1 (.ctor ciByteNil []) <|
    .bind 2 (.ctor ciByteCons [.lit (.nat 255), .var 1]) <|
    .bind 3 (.ctor ciDigestMk (List.replicate 8 StructuredEntry.u32FieldSeed)) <|
    .bind 4 (.ctor ciProdMk [.var 3, .var 2]) <|
    .bind 5 (.ctor ciListNil []) <|
    .bind 6 (.ctor ciListCons [.var 4, .var 5]) <|
    .bind 7 (.ctor ciProdMk [.var 3, .var 0]) <|
    .bind 8 (.ctor ciListNil []) <|
    .bind 9 (.ctor ciListCons [.var 7, .var 8]) <|
    .bind 10 (.ctor ciParamsMk [.var 2, .var 6, .var 6, .var 6, .var 6, .var 9, .var 6]) <|
    .tcall root (.var 10 :: List.replicate 16 StructuredEntry.u32FieldSeed)
  pure { key := .const 0 [], params := [(0, .tobj)], body := seedBody, vars := 11, joins := 0 }

/-- Infer the selected root's parameter shapes from a pre-extracted name map, then discard the
synthetic caller and recheck. -/
def inferWithNames (named : Std.HashMap String Ixon.Address) (src : Src.Program)
    (P : Fir.Program) (root : Fir.FunId) :
    Except String (Fir.Shape.ShapeCert × String) := do
  let some seed := paramsSeedWithNames? named src P root
    | throw "params-entry: expected the VerifyParams constructors and source signature VerifyParams → Nat¹⁶ → Nat"
  let (cert, diag) ← StructuredEntry.inferWithSeed src P seed
  return (cert, s!"VerifyParams seed checked ({diag})")

/-- Infer the selected root's parameter shapes, then discard the synthetic caller and recheck. -/
def infer (env : Ixon.V3.Env) (src : Src.Program) (P : Fir.Program) (root : Fir.FunId) :
    Except String (Fir.Shape.ShapeCert × String) :=
  match (Src.AutoHints.extractNamedMap env).toOption with
  | some named => inferWithNames named src P root
  | none => throw "params-entry: expected the VerifyParams constructors and source signature VerifyParams → Nat¹⁶ → Nat"

private def layoutSummary (cert : Fir.Shape.ShapeCert) (root : Fir.FunId) : String := Id.run do
  let sig := cert.fn root
  let dataIds (xs : List IxCC.Shape.Shape) := xs.filterMap fun
    | .data id => some id
    | _ => none
  let mut ids := dataIds sig.params
  -- Four edges cover VerifyParams → list → pair → digest → word.
  for _ in [0:4] do
    let fields := ids.flatMap fun id => (cert.data? id).toList.flatMap fun d => d.ctors.flatMap Prod.snd
    ids := (ids ++ dataIds fields).eraseDups
  let layouts := ids.map fun id => s!"D{id}={reprStr ((cert.data? id).map (·.ctors))}"
  return s!"params={reprStr sig.params}, result={reprStr sig.ret}, {String.intercalate ", " layouts}"

def descriptor (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (root : Fir.FunId) :
    Except String ParamsDesc :=
  match ParamsDesc.ofProgram? P cert root with
  | some d => .ok d
  | none =>
    .error s!"params-entry: f{root} does not match the VerifyParams record and sixteen UInt32 words: {layoutSummary cert root}"

/-- An installed reader must have the checked alias layout even after representation-changing passes. -/
def install (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (sched : Schedule.CircuitSchedule)
    (lp : TypedLower.LoweredProgram) (desc : ParamsDesc) (i : Nat) (root : Fir.FunId) :
    Except String TypedLower.LoweredProgram := do
  let some target := lp.program.functions.find? (·.name == funName root)
    | throw s!"params-entry: lowered root f{root} is missing"
  let ty := ParamsEntry.wrapPtrTy desc.params.isPtr (.named (TypedRep.dataName desc.params.dataId) [])
  unless target.typeParams.isEmpty && target.params.map Prod.snd == (ty :: List.replicate 16 (.field : Ty)) &&
      target.result == .field do
    throw s!"params-entry: f{root} lowered signature differs from the checked descriptor: {reprStr target.params}, result={reprStr target.result}"
  let reference := TypedLower.dataDecls { P, cert, feat := TypedRep.scanFeatures P, sched }
  for id in [desc.bytes.dataId, desc.digest.dataId, desc.bytesPair.dataId, desc.bytesList.dataId,
             desc.tagsPair.dataId, desc.tagsList.dataId, desc.params.dataId] do
    let name := TypedRep.dataName id
    let some expected := reference.find? (·.name == name)
      | throw s!"params-entry: missing reference enum {name}"
    unless lp.program.enums.find? (·.name == name) == some expected do
      throw s!"params-entry: lowered enum {name} differs from the checked descriptor"
  for reader in ParamsEntry.paramsEntryWithReaders desc (entryName i) root do
    if let some existing := lp.program.functions.find? (·.name == reader.name) then
      unless existing == reader do throw s!"params-entry: generated function name collision: {reader.name}"
  return ParamsEntry.installParamsEntry lp desc (entryName i) root

end IxCC.AiurBackend.ParamsEntryShape
