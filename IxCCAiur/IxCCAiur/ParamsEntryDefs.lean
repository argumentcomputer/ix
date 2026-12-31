import IxCCAiur.WitnessIO
import IxCCAiur.TypedLower
import IxCCAiur.IxVM.Wire

/-! # Structured-Parameter Data Model, Lowered-Shape Descriptor & Generated Readers (`IxCCAiur.ParamsEntryDefs`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ParamsEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId CtorInfo evalCall)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert ValOk ValsOk)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified funName ctorNameOf
   callE vE litE letE seqE matchE addE subE assertion
   hasDoubleColon hasDoubleColon_false_of_no_colon
   qualifyName qualifyTy qualifyExpr qualifyPat qualifyExprF
   qualifyName_funName isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
  (Rep Features scanFeatures repOf dataName dataQName dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.World (worldHasFn_of_check)
open IxCC.AiurBackend.WitnessIO
  (ByteStreamRel DataByteListDesc DataByteListRel IxVMIOWorld
   streamToDataByteListName streamToDataByteListBody)
open IxCCAiur.IxVM.Wire (DigestWords Addr64)

/-! ## Section 1: Pure `VerifyParams` & `DigestWords` Data Model -/

/-- The eight 32-bit little-endian words of a `DigestWords` as a `List Nat`. -/
def digestToNats (d : DigestWords) : List Nat :=
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

/-- The eight 32-bit little-endian words of a `DigestWords` cast into field `F`. -/
def digestToFields {F : Type} [NatCast F] (d : DigestWords) : List F :=
  (digestToNats d).map (Nat.cast : Nat → F)

/-- Every word of `d : DigestWords` is strictly below `2^32`. -/
def digestAllLt32 (d : DigestWords) : Prop :=
  d.w0 < 2 ^ 32 ∧ d.w1 < 2 ^ 32 ∧ d.w2 < 2 ^ 32 ∧ d.w3 < 2 ^ 32 ∧
  d.w4 < 2 ^ 32 ∧ d.w5 < 2 ^ 32 ∧ d.w6 < 2 ^ 32 ∧ d.w7 < 2 ^ 32

/-- The sixteen 32-bit little-endian words of an `Addr64` (`lo` followed by `hi`) as a `List Nat`. -/
def addr64ToNats (a : Addr64) : List Nat :=
  [a.lo.w0, a.lo.w1, a.lo.w2, a.lo.w3, a.lo.w4, a.lo.w5, a.lo.w6, a.lo.w7,
   a.hi.w0, a.hi.w1, a.hi.w2, a.hi.w3, a.hi.w4, a.hi.w5, a.hi.w6, a.hi.w7]

/-- The sixteen 32-bit little-endian words of an `Addr64` cast into field `F`. -/
def addr64ToFields {F : Type} [NatCast F] (a : Addr64) : List F :=
  (addr64ToNats a).map (Nat.cast : Nat → F)

/-- Every word of `a : Addr64` (`a.lo` and `a.hi`) is strictly below `2^32`. -/
def addr64AllLt32 (a : Addr64) : Prop :=
  digestAllLt32 a.lo ∧ digestAllLt32 a.hi

/-- Pure structured prover parameters supplied across the 7 witness channels:
claim bytes (channel 0), trees (channel 1), constant records (channel 2),
reducibility hint tags (channel 3), literal blobs (channel 4), role tables
(channel 6), and model advice (channel 7). -/
structure VerifyParams where
  claim  : List UInt8
  consts : List (DigestWords × List UInt8)
  blobs  : List (DigestWords × List UInt8)
  roles  : List (DigestWords × List UInt8)
  trees  : List (DigestWords × List UInt8)
  hints  : List (DigestWords × Nat)
  advice : List (DigestWords × List UInt8)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Every digest key occurring in any channel of `p` satisfies `digestAllLt32`. -/
def VerifyParams.allKeysLt32 (p : VerifyParams) : Prop :=
  (∀ x ∈ p.consts, digestAllLt32 x.1) ∧
  (∀ x ∈ p.blobs, digestAllLt32 x.1) ∧
  (∀ x ∈ p.roles, digestAllLt32 x.1) ∧
  (∀ x ∈ p.trees, digestAllLt32 x.1) ∧
  (∀ x ∈ p.hints, digestAllLt32 x.1) ∧
  (∀ x ∈ p.advice, digestAllLt32 x.1)

/-- Every hint tag in `p.hints` is strictly below `2^56` (`natLimit`). -/
def VerifyParams.allHintsLt56 (p : VerifyParams) : Prop :=
  ∀ x ∈ p.hints, x.2 < natLimit

/-! ## Section 2: Parametric Lowered-Shape Descriptor (`ParamsDesc`) & Decidable Matcher -/

/-- Lowered `DataDecl` descriptor for a monomorphic byte list (`nil | cons(byte, &D<id>)`). -/
structure ByteListLayoutDesc where
  dataId : Nat
  idxNil : Nat
  idxCons : Nat
  nilCtor : String
  consCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Lowered `DataDecl` descriptor for an 8-word digest struct (`mk(w0..w7)`). -/
structure DigestLayoutDesc where
  dataId : Nat
  idxMk : Nat
  mkCtor : String
  isPtr : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Lowered `DataDecl` descriptor for a 2-field pair (`mk(fst, snd)`). -/
structure PairLayoutDesc where
  dataId : Nat
  idxMk : Nat
  mkCtor : String
  isPtr : Bool
  fstNeedsPtr : Bool
  sndNeedsPtr : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Lowered `DataDecl` descriptor for a 2-constructor linked list (`nil | cons(hd, tl)`). -/
structure ListLayoutDesc where
  dataId : Nat
  idxNil : Nat
  idxCons : Nat
  nilCtor : String
  consCtor : String
  isPtr : Bool
  headNeedsPtr : Bool
  tailNeedsPtr : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Lowered `DataDecl` descriptor for the 7-field `VerifyParams` record. -/
structure ParamsStructLayoutDesc where
  dataId : Nat
  idxMk : Nat
  mkCtor : String
  isPtr : Bool
  claimNeedsPtr : Bool
  constsNeedsPtr : Bool
  blobsNeedsPtr : Bool
  rolesNeedsPtr : Bool
  treesNeedsPtr : Bool
  hintsNeedsPtr : Bool
  adviceNeedsPtr : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Full lowered-shape descriptor connecting `VerifyParams` to a concrete `(P, cert)`. -/
structure ParamsDesc where
  bytes : ByteListLayoutDesc
  digest : DigestLayoutDesc
  bytesPair : PairLayoutDesc
  bytesList : ListLayoutDesc
  tagsPair : PairLayoutDesc
  tagsList : ListLayoutDesc
  params : ParamsStructLayoutDesc
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Convert `desc.bytes` into `WitnessIO.DataByteListDesc`. -/
def ParamsDesc.byteListDesc (desc : ParamsDesc) : DataByteListDesc :=
  { enumName := dataName desc.bytes.dataId
    nilCtor := desc.bytes.nilCtor
    consCtor := desc.bytes.consCtor }

/-- Shape predicate for a byte (`< 256`) stored as an inline `.field` (either `.word .w8`,
`.nat`, or `.natLt b` with `256 ≤ b`). -/
def byteShapeOk (P : Program) (cert : ShapeCert) (feat : Features) (sh : Shape) : Bool :=
  match sh with
  | .word .w8 => decide (repOf P cert feat sh = .w8)
  | .nat => decide (repOf P cert feat sh = .nat natLimit)
  | .natLt b => decide (256 ≤ b ∧ repOf P cert feat sh = .nat b)
  | _ => false

/-- Shape predicate for a 32-bit word (`< 2^32`) stored as an inline `.field`
(`.nat` or `.natLt b` with `2^32 ≤ b`). -/
def u32ShapeOk (P : Program) (cert : ShapeCert) (feat : Features) (sh : Shape) : Bool :=
  match sh with
  | .nat => decide (repOf P cert feat sh = .nat natLimit)
  | .natLt b => decide (2 ^ 32 ≤ b ∧ repOf P cert feat sh = .nat b)
  | _ => false

/-- Shape predicate for a 56-bit `Nat` (`< natLimit`) stored as an inline `.field`
(`.nat` or `.natLt b` with `natLimit ≤ b`). -/
def u56ShapeOk (P : Program) (cert : ShapeCert) (feat : Features) (sh : Shape) : Bool :=
  match sh with
  | .nat => decide (repOf P cert feat sh = .nat natLimit)
  | .natLt b => decide (natLimit ≤ b ∧ repOf P cert feat sh = .nat b)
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

/-- Check `desc.bytes` matches `(P, cert, feat)`. -/
def checkByteListDesc (P : Program) (cert : ShapeCert) (feat : Features)
    (d : ByteListLayoutDesc) : Bool :=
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

/-- Check `desc.digest` matches `(P, cert, feat)`. -/
def checkDigestDesc (P : Program) (cert : ShapeCert) (feat : Features)
    (d : DigestLayoutDesc) : Bool :=
  match cert.data? d.dataId with
  | none => false
  | some D =>
    (dataIsPtr P cert feat d.dataId == d.isPtr) &&
    match ctorFieldsAt? P D d.idxMk d.mkCtor 8 with
    | some [s0, s1, s2, s3, s4, s5, s6, s7] =>
      u32ShapeOk P cert feat s0 && u32ShapeOk P cert feat s1 &&
      u32ShapeOk P cert feat s2 && u32ShapeOk P cert feat s3 &&
      u32ShapeOk P cert feat s4 && u32ShapeOk P cert feat s5 &&
      u32ShapeOk P cert feat s6 && u32ShapeOk P cert feat s7
    | _ => false

/-- Check a 2-field pair layout (`fst` is `dFst`, `snd` satisfies `sndOk` with rep `sndRep`). -/
def checkPairDesc (P : Program) (cert : ShapeCert) (feat : Features)
    (d : PairLayoutDesc) (dFst : Nat) (sndOk : Shape → Bool) : Bool :=
  match cert.data? d.dataId with
  | none => false
  | some D =>
    (dataIsPtr P cert feat d.dataId == d.isPtr) &&
    match ctorFieldsAt? P D d.idxMk d.mkCtor 2 with
    | some [shFst, shSnd] =>
      dataShapeOk P cert feat dFst shFst &&
      sndOk shSnd &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat shFst) == d.fstNeedsPtr) &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat shSnd) == d.sndNeedsPtr)
    | _ => false

/-- Check a 2-constructor linked-list layout over element data ID `dElem`. -/
def checkListDesc (P : Program) (cert : ShapeCert) (feat : Features)
    (d : ListLayoutDesc) (dElem : Nat) : Bool :=
  match cert.data? d.dataId with
  | none => false
  | some D =>
    (dataIsPtr P cert feat d.dataId == d.isPtr) &&
    match ctorFieldsAt? P D d.idxNil d.nilCtor 0,
          ctorFieldsAt? P D d.idxCons d.consCtor 2 with
    | some [], some [shHd, shTl] =>
      dataShapeOk P cert feat dElem shHd &&
      dataShapeOk P cert feat d.dataId shTl &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat shHd) == d.headNeedsPtr) &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat shTl) == d.tailNeedsPtr)
    | _, _ => false

/-- Check `desc.params` matches the 7-field `VerifyParams` record in `(P, cert, feat)`. -/
def checkParamsStructDesc (P : Program) (cert : ShapeCert) (feat : Features)
    (desc : ParamsDesc) : Bool :=
  let d := desc.params
  match cert.data? d.dataId with
  | none => false
  | some D =>
    (dataIsPtr P cert feat d.dataId == d.isPtr) &&
    match ctorFieldsAt? P D d.idxMk d.mkCtor 7 with
    | some [sClaim, sConsts, sBlobs, sRoles, sTrees, sHints, sAdvice] =>
      dataShapeOk P cert feat desc.bytes.dataId sClaim &&
      dataShapeOk P cert feat desc.bytesList.dataId sConsts &&
      dataShapeOk P cert feat desc.bytesList.dataId sBlobs &&
      dataShapeOk P cert feat desc.bytesList.dataId sRoles &&
      dataShapeOk P cert feat desc.bytesList.dataId sTrees &&
      dataShapeOk P cert feat desc.tagsList.dataId sHints &&
      dataShapeOk P cert feat desc.bytesList.dataId sAdvice &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat sClaim) == d.claimNeedsPtr) &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat sConsts) == d.constsNeedsPtr) &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat sBlobs) == d.blobsNeedsPtr) &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat sRoles) == d.rolesNeedsPtr) &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat sTrees) == d.treesNeedsPtr) &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat sHints) == d.hintsNeedsPtr) &&
      (dataFieldNeedsPtr P cert feat d.dataId (repOf P cert feat sAdvice) == d.adviceNeedsPtr)
    | _ => false

/-- **Decidable full descriptor check (`ParamsDesc.matches`)**: verifies all seven
inductive layouts in `desc` AND verifies that `root` in `P` takes 17 parameters
`(p : D<params>, d0..d15 : u32-compat Nat)` whose parameter shapes align with
`(fd.params.map Prod.fst).map (cert.fn root).var` and returns a single-field `Nat`. -/
def ParamsDesc.matches (desc : ParamsDesc) (P : Program) (cert : ShapeCert)
    (root : FunId) : Bool :=
  let feat := scanFeatures P
  checkByteListDesc P cert feat desc.bytes &&
  checkDigestDesc P cert feat desc.digest &&
  checkPairDesc P cert feat desc.bytesPair desc.digest.dataId
    (dataShapeOk P cert feat desc.bytes.dataId) &&
  checkListDesc P cert feat desc.bytesList desc.bytesPair.dataId &&
  checkPairDesc P cert feat desc.tagsPair desc.digest.dataId
    (u56ShapeOk P cert feat) &&
  checkListDesc P cert feat desc.tagsList desc.tagsPair.dataId &&
  checkParamsStructDesc P cert feat desc &&
  match P.fun? root with
  | none => false
  | some fd =>
    let fsh := cert.fn root
    ((fd.params.map Prod.fst).map fsh.var == fsh.params) &&
    (repOf P cert feat fsh.ret).isFieldNat &&
    match fsh.params with
    | [shP, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] =>
      dataShapeOk P cert feat desc.params.dataId shP &&
      u32ShapeOk P cert feat s0 && u32ShapeOk P cert feat s1 &&
      u32ShapeOk P cert feat s2 && u32ShapeOk P cert feat s3 &&
      u32ShapeOk P cert feat s4 && u32ShapeOk P cert feat s5 &&
      u32ShapeOk P cert feat s6 && u32ShapeOk P cert feat s7 &&
      u32ShapeOk P cert feat s8 && u32ShapeOk P cert feat s9 &&
      u32ShapeOk P cert feat s10 && u32ShapeOk P cert feat s11 &&
      u32ShapeOk P cert feat s12 && u32ShapeOk P cert feat s13 &&
      u32ShapeOk P cert feat s14 && u32ShapeOk P cert feat s15
    | _ => false

/-- Extract a `.data d` ID from a `Shape`. -/
private def shapeDataId? : Shape → Option Nat
  | .data d => some d
  | _ => none

/-- Find a constructor of `D` in `P.ctors` with exact arity `arity`, returning
`(ctorIdx, loweredCtorName, fieldShapes)`. -/
def findCtorOfArity? (P : Program) (D : DataDecl CtorKey) (arity : Nat) :
    Option (Nat × String × List Shape) :=
  go 0 P.ctors
where
  go (idx : Nat) : List IxCC.Lam.CtorInfo → Option (Nat × String × List Shape)
    | [] => none
    | entry :: rest =>
      if entry.arity == arity then
        match D.ctors.find? (fun p => p.1 == entry.key) with
        | some (_, fl) =>
          if fl.length == arity then some (idx, ctorNameOf idx entry.key, fl)
          else go (idx + 1) rest
        | none => go (idx + 1) rest
      else go (idx + 1) rest

/-- Unvalidated descriptor extraction from `(P, cert, root)`. -/
def ParamsDesc.inferRaw? (P : Program) (cert : ShapeCert) (root : FunId) : Option ParamsDesc := do
  let _ ← P.fun? root
  let feat := scanFeatures P
  let fsh := cert.fn root
  let shP ← match fsh.params with
    | [shP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => some shP
    | _ => none
  let paramsId ← shapeDataId? shP
  let dParams ← cert.data? paramsId
  let (paramsIdx, paramsCtor, paramsFl) ← findCtorOfArity? P dParams 7
  let (sClaim, sConsts, sBlobs, sRoles, sTrees, sHints, sAdvice) ← match paramsFl with
    | [s0, s1, s2, s3, s4, s5, s6] => some (s0, s1, s2, s3, s4, s5, s6)
    | _ => none
  let bytesId ← shapeDataId? sClaim
  let bytesListId ← shapeDataId? sConsts
  let tagsListId ← shapeDataId? sHints
  let dBytes ← cert.data? bytesId
  let (bIdxNil, bNilCtor, _) ← findCtorOfArity? P dBytes 0
  let (bIdxCons, bConsCtor, _) ← findCtorOfArity? P dBytes 2
  let bytesDesc : ByteListLayoutDesc :=
    { dataId := bytesId, idxNil := bIdxNil, idxCons := bIdxCons,
      nilCtor := bNilCtor, consCtor := bConsCtor }
  let dBList ← cert.data? bytesListId
  let (blIdxNil, blNilCtor, _) ← findCtorOfArity? P dBList 0
  let (blIdxCons, blConsCtor, blFl) ← findCtorOfArity? P dBList 2
  let (blHdSh, blTlSh) ← match blFl with
    | [h, t] => some (h, t)
    | _ => none
  let bytesPairId ← shapeDataId? blHdSh
  let bytesListDesc : ListLayoutDesc :=
    { dataId := bytesListId, idxNil := blIdxNil, idxCons := blIdxCons,
      nilCtor := blNilCtor, consCtor := blConsCtor,
      isPtr := dataIsPtr P cert feat bytesListId,
      headNeedsPtr := dataFieldNeedsPtr P cert feat bytesListId (repOf P cert feat blHdSh),
      tailNeedsPtr := dataFieldNeedsPtr P cert feat bytesListId (repOf P cert feat blTlSh) }
  let dBPair ← cert.data? bytesPairId
  let (bpIdxMk, bpMkCtor, bpFl) ← findCtorOfArity? P dBPair 2
  let (bpFstSh, bpSndSh) ← match bpFl with
    | [f, s] => some (f, s)
    | _ => none
  let digestId ← shapeDataId? bpFstSh
  let bytesPairDesc : PairLayoutDesc :=
    { dataId := bytesPairId, idxMk := bpIdxMk, mkCtor := bpMkCtor,
      isPtr := dataIsPtr P cert feat bytesPairId,
      fstNeedsPtr := dataFieldNeedsPtr P cert feat bytesPairId (repOf P cert feat bpFstSh),
      sndNeedsPtr := dataFieldNeedsPtr P cert feat bytesPairId (repOf P cert feat bpSndSh) }
  let dDigest ← cert.data? digestId
  let (digIdxMk, digMkCtor, _) ← findCtorOfArity? P dDigest 8
  let digestDesc : DigestLayoutDesc :=
    { dataId := digestId, idxMk := digIdxMk, mkCtor := digMkCtor,
      isPtr := dataIsPtr P cert feat digestId }
  let dTList ← cert.data? tagsListId
  let (tlIdxNil, tlNilCtor, _) ← findCtorOfArity? P dTList 0
  let (tlIdxCons, tlConsCtor, tlFl) ← findCtorOfArity? P dTList 2
  let (tlHdSh, tlTlSh) ← match tlFl with
    | [h, t] => some (h, t)
    | _ => none
  let tagsPairId ← shapeDataId? tlHdSh
  let tagsListDesc : ListLayoutDesc :=
    { dataId := tagsListId, idxNil := tlIdxNil, idxCons := tlIdxCons,
      nilCtor := tlNilCtor, consCtor := tlConsCtor,
      isPtr := dataIsPtr P cert feat tagsListId,
      headNeedsPtr := dataFieldNeedsPtr P cert feat tagsListId (repOf P cert feat tlHdSh),
      tailNeedsPtr := dataFieldNeedsPtr P cert feat tagsListId (repOf P cert feat tlTlSh) }
  let dTPair ← cert.data? tagsPairId
  let (tpIdxMk, tpMkCtor, tpFl) ← findCtorOfArity? P dTPair 2
  let (tpFstSh, tpSndSh) ← match tpFl with
    | [f, s] => some (f, s)
    | _ => none
  let tagsPairDesc : PairLayoutDesc :=
    { dataId := tagsPairId, idxMk := tpIdxMk, mkCtor := tpMkCtor,
      isPtr := dataIsPtr P cert feat tagsPairId,
      fstNeedsPtr := dataFieldNeedsPtr P cert feat tagsPairId (repOf P cert feat tpFstSh),
      sndNeedsPtr := dataFieldNeedsPtr P cert feat tagsPairId (repOf P cert feat tpSndSh) }
  let paramsDesc : ParamsStructLayoutDesc :=
    { dataId := paramsId, idxMk := paramsIdx, mkCtor := paramsCtor,
      isPtr := dataIsPtr P cert feat paramsId,
      claimNeedsPtr := dataFieldNeedsPtr P cert feat paramsId (repOf P cert feat sClaim),
      constsNeedsPtr := dataFieldNeedsPtr P cert feat paramsId (repOf P cert feat sConsts),
      blobsNeedsPtr := dataFieldNeedsPtr P cert feat paramsId (repOf P cert feat sBlobs),
      rolesNeedsPtr := dataFieldNeedsPtr P cert feat paramsId (repOf P cert feat sRoles),
      treesNeedsPtr := dataFieldNeedsPtr P cert feat paramsId (repOf P cert feat sTrees),
      hintsNeedsPtr := dataFieldNeedsPtr P cert feat paramsId (repOf P cert feat sHints),
      adviceNeedsPtr := dataFieldNeedsPtr P cert feat paramsId (repOf P cert feat sAdvice) }
  pure
    { bytes := bytesDesc, digest := digestDesc,
      bytesPair := bytesPairDesc, bytesList := bytesListDesc,
      tagsPair := tagsPairDesc, tagsList := tagsListDesc,
      params := paramsDesc }

/-- Automatically infer and validate a `ParamsDesc` from `(P, cert, root)` for a 17-argument
`VerifyParams`-taking verifier `root(p, d0..d15) -> Nat`. -/
def ParamsDesc.ofProgram? (P : Program) (cert : ShapeCert) (root : FunId) : Option ParamsDesc :=
  match ParamsDesc.inferRaw? P cert root with
  | some desc => if desc.matches P cert root then some desc else none
  | none => none

/-- Soundness of `ParamsDesc.ofProgram?`: any inferred descriptor satisfies `ParamsDesc.matches`. -/
theorem ParamsDesc.ofProgram?_matches {P : Program} {cert : ShapeCert} {root : FunId}
    {desc : ParamsDesc} (h : ParamsDesc.ofProgram? P cert root = some desc) :
    desc.matches P cert root = true := by
  unfold ParamsDesc.ofProgram? at h
  cases hr : ParamsDesc.inferRaw? P cert root with
  | none => rw [hr] at h; cases h
  | some d =>
    rw [hr] at h
    dsimp only at h
    split at h
    · rename_i hm
      cases h
      exact hm
    · cases h

/-! ## Section 3: Pure `Fir` Value Encodings (`firEnc*`) -/

/-- Build `Fir.CtorInfo` for constructor table index `idx` in `P`. -/
def ctorInfoAt (P : Program) (idx : Nat) : CtorInfo :=
  match P.ctors[idx]? with
  | some entry =>
    { key := entry.key, tag := entry.tag, nobj := entry.arity,
      fieldKinds := List.replicate entry.arity .shared }
  | none => default

/-- Encode `List UInt8` into `Fir.Val` at `desc.bytes`. -/
def firEncBytes (P : Program) (desc : ParamsDesc) : List UInt8 → Fir.Val
  | [] => .ctor (ctorInfoAt P desc.bytes.idxNil) []
  | b :: bs => .ctor (ctorInfoAt P desc.bytes.idxCons)
      [.lit (.nat b.toNat), firEncBytes P desc bs]

/-- Encode `DigestWords` into `Fir.Val` at `desc.digest`. -/
def firEncDigestVal (P : Program) (desc : ParamsDesc) (d : DigestWords) : Fir.Val :=
  .ctor (ctorInfoAt P desc.digest.idxMk) ((digestToNats d).map fun n => .lit (.nat n))

/-- Encode `DigestWords` as 8 flat `Fir.Val` `.lit (.nat _)` arguments. -/
def firEncDigestArgs (d : DigestWords) : List Fir.Val :=
  (digestToNats d).map fun n => .lit (.nat n)

/-- Encode `Addr64` as 16 flat `Fir.Val` `.lit (.nat _)` arguments. -/
def firEncAddr64Args (a : Addr64) : List Fir.Val :=
  (addr64ToNats a).map fun n => .lit (.nat n)

/-- Encode a keyed byte-list entry `(k, bs)` into `Fir.Val` at `desc.bytesPair`. -/
def firEncBytesPair (P : Program) (desc : ParamsDesc) (kb : DigestWords × List UInt8) : Fir.Val :=
  .ctor (ctorInfoAt P desc.bytesPair.idxMk)
    [firEncDigestVal P desc kb.1, firEncBytes P desc kb.2]

/-- Encode a keyed byte-list association list into `Fir.Val` at `desc.bytesList`. -/
def firEncBytesList (P : Program) (desc : ParamsDesc) :
    List (DigestWords × List UInt8) → Fir.Val
  | [] => .ctor (ctorInfoAt P desc.bytesList.idxNil) []
  | kb :: rest => .ctor (ctorInfoAt P desc.bytesList.idxCons)
      [firEncBytesPair P desc kb, firEncBytesList P desc rest]

/-- Encode a keyed hint-tag entry `(k, tag)` into `Fir.Val` at `desc.tagsPair`. -/
def firEncTagsPair (P : Program) (desc : ParamsDesc) (kt : DigestWords × Nat) : Fir.Val :=
  .ctor (ctorInfoAt P desc.tagsPair.idxMk)
    [firEncDigestVal P desc kt.1, .lit (.nat kt.2)]

/-- Encode a keyed hint-tag association list into `Fir.Val` at `desc.tagsList`. -/
def firEncTagsList (P : Program) (desc : ParamsDesc) :
    List (DigestWords × Nat) → Fir.Val
  | [] => .ctor (ctorInfoAt P desc.tagsList.idxNil) []
  | kt :: rest => .ctor (ctorInfoAt P desc.tagsList.idxCons)
      [firEncTagsPair P desc kt, firEncTagsList P desc rest]

/-- Encode a full `VerifyParams` into `Fir.Val` at `desc.params`. -/
def firEncParams (P : Program) (desc : ParamsDesc) (p : VerifyParams) : Fir.Val :=
  .ctor (ctorInfoAt P desc.params.idxMk)
    [firEncBytes P desc p.claim,
     firEncBytesList P desc p.consts,
     firEncBytesList P desc p.blobs,
     firEncBytesList P desc p.roles,
     firEncBytesList P desc p.trees,
     firEncTagsList P desc p.hints,
     firEncBytesList P desc p.advice]

/-! ## Section 4: Generated Formal Aiur Reader & Entry ASTs -/

/-- Conditionally heap-box an expression with `.store` when `boxed = true`. -/
def wrapStore (boxed : Bool) (e : Lower.Expr) : Lower.Expr :=
  if boxed then .store e else e

/-- Conditionally wrap an Aiur type with `.ptr` when `boxed = true`. -/
def wrapPtrTy (boxed : Bool) (t : Lower.Ty) : Lower.Ty :=
  if boxed then .ptr t else t

/-- Unqualified helper name for the 2-lookup `< 2^32` range check. -/
def checkU32Name : String := "_ixvm_check_u32"

/-- Unqualified helper name for the 8-word digest reader. -/
def readDigestName (desc : ParamsDesc) : String :=
  "_ixvm_read_digest_" ++ dataName desc.digest.dataId

/-- Unqualified helper name for the counted `List (DigestWords × ByteList)` reader. -/
def readKeyedBytesName (desc : ParamsDesc) : String :=
  "_ixvm_read_keyed_bytes_" ++ dataName desc.bytesList.dataId

/-- Unqualified helper name for the zero-copy `Bytes::Stream` keyed-bytes reader. -/
def readKeyedBytesStreamName (desc : ParamsDesc) : String :=
  "_ixvm_read_keyed_bytes_stream_" ++ dataName desc.bytesList.dataId

/-- Unqualified helper name for the counted `List (DigestWords × Nat)` reader. -/
def readKeyedTagsName (desc : ParamsDesc) : String :=
  "_ixvm_read_keyed_tags_" ++ dataName desc.tagsList.dataId

/-- Unqualified helper name for the 7-channel `VerifyParams` reader. -/
def readParamsName (desc : ParamsDesc) : String :=
  "_ixvm_read_params_" ++ dataName desc.params.dataId

/-- Unqualified helper name for the zero-copy `Bytes::Stream` 7-channel `VerifyParams` reader. -/
def readParamsStreamName (desc : ParamsDesc) : String :=
  "_ixvm_read_params_stream_" ++ dataName desc.params.dataId

/-- Public parameter names for `IxVM::verify_claim(d0..d15 : Field) -> ()`. -/
def paramsEntryParamNames : List String :=
  ["d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7",
   "d8", "d9", "d10", "d11", "d12", "d13", "d14", "d15"]

/-- Elaborated body of a 16-word passthrough alias wrapper (`assertOk = false`),
such as `IxVM::verify_claim(d0..d15 : Field) -> () { Prog::main0(d0..d15) }`. -/
def paramsAliasBodyF (F : Type) (targetQName : String) : Aiur.Generic.Expr F :=
  .call targetQName (some []) (paramsEntryParamNames.map fun p => .var p)

theorem isPlainExpr_paramsAliasBodyF (F : Type) (targetQName : String) :
    isPlainExpr (paramsAliasBodyF F targetQName) = true := by
  simp [paramsAliasBodyF, paramsEntryParamNames, isPlainExpr, isPlainList]

/-- Body of `Prog::_ixvm_check_u32(x : Field) -> Field`:
unpacks 4 LE bytes via `"bytes_le"`, validates them with two `UInt8::from_fields`
pair lookups, and asserts Horner recomposition equals `x` (`x < 2^32`). -/
def checkU32Body : Lower.Expr :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .wildcard, .wildcard, .wildcard, .wildcard])
    (.hint (.array .field 8) (vE "x") "bytes_le") <|
  seqE (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  seqE (callE "UInt8::from_fields" [vE "b2", vE "b3"]) <|
  letE "rec"
    (addE (vE "b0") (.binary .mul (litE 256)
      (addE (vE "b1") (.binary .mul (litE 256)
        (addE (vE "b2") (.binary .mul (litE 256) (vE "b3"))))))) <|
  seqE (.builtin (.assertEq (assertion "ixvm.params u32 range check")) [vE "rec", vE "x"]) <|
  vE "x"

/-- `Prog::_ixvm_check_u32` function definition. -/
def checkU32Fn : Lower.Fn :=
  { name := checkU32Name
    params := [("x", .field)]
    result := .field
    isInline := false
    body := checkU32Body }

/-- Body of `Prog::_ixvm_read_digest_<D>(ch, i : Field) -> D<digest>` (or `&D<digest>`):
hints 8 words via `"ixvm.params.key"`, checks each `< 2^32` via `_ixvm_check_u32`,
and builds the lowered `DigestWords` value. -/
def readDigestBody (desc : ParamsDesc) : Lower.Expr :=
  .letValue (.tuple [.bind "w0", .bind "w1", .bind "w2", .bind "w3",
                     .bind "w4", .bind "w5", .bind "w6", .bind "w7"])
    (.hint (.tuple [.field, .field, .field, .field, .field, .field, .field, .field])
      (.tuple [vE "ch", vE "i"]) "ixvm.params.key") <|
  letE "u0" (callE checkU32Name [vE "w0"]) <|
  letE "u1" (callE checkU32Name [vE "w1"]) <|
  letE "u2" (callE checkU32Name [vE "w2"]) <|
  letE "u3" (callE checkU32Name [vE "w3"]) <|
  letE "u4" (callE checkU32Name [vE "w4"]) <|
  letE "u5" (callE checkU32Name [vE "w5"]) <|
  letE "u6" (callE checkU32Name [vE "w6"]) <|
  letE "u7" (callE checkU32Name [vE "w7"]) <|
  wrapStore desc.digest.isPtr
    (.construct (dataName desc.digest.dataId) (some []) desc.digest.mkCtor
      [vE "u0", vE "u1", vE "u2", vE "u3", vE "u4", vE "u5", vE "u6", vE "u7"])

/-- `Prog::_ixvm_read_digest_<D>` function definition. -/
def readDigestFn (desc : ParamsDesc) : Lower.Fn :=
  { name := readDigestName desc
    params := [("ch", .field), ("i", .field)]
    result := wrapPtrTy desc.digest.isPtr (.named (dataName desc.digest.dataId) [])
    isInline := false
    body := readDigestBody desc }

/-- Body of `Prog::_ixvm_read_keyed_bytes_<D>(ch, i, n : Field)`:
reads a counted list of `(DigestWords, ByteList)` entries using `readDigest`,
`"ixvm.params.span"` `(off, len)`, `IxVMIO::read_byte_stream`, and `streamToDataByteList`. -/
def readKeyedBytesBody (desc : ParamsDesc) : Lower.Expr :=
  matchE (vE "n")
    [(.literal 0,
      wrapStore desc.bytesList.isPtr
        (.construct (dataName desc.bytesList.dataId) (some []) desc.bytesList.nilCtor [])),
     (.wildcard,
      letE "k" (callE (readDigestName desc) [vE "ch", vE "i"]) <|
      .letValue (.tuple [.bind "off", .bind "len"])
        (.hint (.tuple [.field, .field]) (.tuple [vE "ch", vE "i"]) "ixvm.params.span") <|
      letE "s" (callE "IxVMIO::read_byte_stream" [vE "ch", vE "off", vE "len"]) <|
      letE "bs" (callE (streamToDataByteListName desc.byteListDesc) [vE "s"]) <|
      letE "pair" (wrapStore desc.bytesPair.isPtr
        (.construct (dataName desc.bytesPair.dataId) (some []) desc.bytesPair.mkCtor
          [wrapStore desc.bytesPair.fstNeedsPtr (vE "k"),
           wrapStore desc.bytesPair.sndNeedsPtr (vE "bs")])) <|
      letE "tl" (callE (readKeyedBytesName desc)
        [vE "ch", addE (vE "i") (litE 1), subE (vE "n") (litE 1)]) <|
      wrapStore desc.bytesList.isPtr
        (.construct (dataName desc.bytesList.dataId) (some []) desc.bytesList.consCtor
          [wrapStore desc.bytesList.headNeedsPtr (vE "pair"),
           wrapStore desc.bytesList.tailNeedsPtr (vE "tl")]))]

/-- `Prog::_ixvm_read_keyed_bytes_<D>` function definition. -/
def readKeyedBytesFn (desc : ParamsDesc) : Lower.Fn :=
  { name := readKeyedBytesName desc
    params := [("ch", .field), ("i", .field), ("n", .field)]
    result := wrapPtrTy desc.bytesList.isPtr (.named (dataName desc.bytesList.dataId) [])
    isInline := false
    body := readKeyedBytesBody desc }

/-- Body of `Prog::_ixvm_read_keyed_bytes_stream_<D>(ch, i, n : Field)`:
zero-copy `Bytes::Stream` counterpart of `readKeyedBytesBody` (when `ByteList → Bytes::Stream`
elimination fired), storing `IxVMIO::read_byte_stream` directly without `streamToDataByteList`. -/
def readKeyedBytesStreamBody (desc : ParamsDesc) : Lower.Expr :=
  matchE (vE "n")
    [(.literal 0,
      wrapStore desc.bytesList.isPtr
        (.construct (dataName desc.bytesList.dataId) (some []) desc.bytesList.nilCtor [])),
     (.wildcard,
      letE "k" (callE (readDigestName desc) [vE "ch", vE "i"]) <|
      .letValue (.tuple [.bind "off", .bind "len"])
        (.hint (.tuple [.field, .field]) (.tuple [vE "ch", vE "i"]) "ixvm.params.span") <|
      letE "s" (callE "IxVMIO::read_byte_stream" [vE "ch", vE "off", vE "len"]) <|
      letE "pair" (wrapStore desc.bytesPair.isPtr
        (.construct (dataName desc.bytesPair.dataId) (some []) desc.bytesPair.mkCtor
          [wrapStore desc.bytesPair.fstNeedsPtr (vE "k"),
           wrapStore desc.bytesPair.sndNeedsPtr (vE "s")])) <|
      letE "tl" (callE (readKeyedBytesStreamName desc)
        [vE "ch", addE (vE "i") (litE 1), subE (vE "n") (litE 1)]) <|
      wrapStore desc.bytesList.isPtr
        (.construct (dataName desc.bytesList.dataId) (some []) desc.bytesList.consCtor
          [wrapStore desc.bytesList.headNeedsPtr (vE "pair"),
           wrapStore desc.bytesList.tailNeedsPtr (vE "tl")]))]

/-- `Prog::_ixvm_read_keyed_bytes_stream_<D>` function definition. -/
def readKeyedBytesStreamFn (desc : ParamsDesc) : Lower.Fn :=
  { name := readKeyedBytesStreamName desc
    params := [("ch", .field), ("i", .field), ("n", .field)]
    result := wrapPtrTy desc.bytesList.isPtr (.named (dataName desc.bytesList.dataId) [])
    isInline := false
    body := readKeyedBytesStreamBody desc }

/-- Body of `Prog::_ixvm_read_keyed_tags_<D>(ch, i, n : Field)`:
reads a counted list of `(DigestWords, Nat)` entries using `readDigest` and
`IxVMIO::read_tag`. -/
def readKeyedTagsBody (desc : ParamsDesc) : Lower.Expr :=
  matchE (vE "n")
    [(.literal 0,
      wrapStore desc.tagsList.isPtr
        (.construct (dataName desc.tagsList.dataId) (some []) desc.tagsList.nilCtor [])),
     (.wildcard,
      letE "k" (callE (readDigestName desc) [vE "ch", vE "i"]) <|
      letE "keyArr" (.hint (.array .field 64) (.tuple [vE "ch", vE "i"]) "ixvm.params.tagkey") <|
      letE "tag" (callE "IxVMIO::read_tag64" [vE "ch", vE "keyArr"]) <|
      letE "pair" (wrapStore desc.tagsPair.isPtr
        (.construct (dataName desc.tagsPair.dataId) (some []) desc.tagsPair.mkCtor
          [wrapStore desc.tagsPair.fstNeedsPtr (vE "k"),
           wrapStore desc.tagsPair.sndNeedsPtr (vE "tag")])) <|
      letE "tl" (callE (readKeyedTagsName desc)
        [vE "ch", addE (vE "i") (litE 1), subE (vE "n") (litE 1)]) <|
      wrapStore desc.tagsList.isPtr
        (.construct (dataName desc.tagsList.dataId) (some []) desc.tagsList.consCtor
          [wrapStore desc.tagsList.headNeedsPtr (vE "pair"),
           wrapStore desc.tagsList.tailNeedsPtr (vE "tl")]))]

/-- `Prog::_ixvm_read_keyed_tags_<D>` function definition. -/
def readKeyedTagsFn (desc : ParamsDesc) : Lower.Fn :=
  { name := readKeyedTagsName desc
    params := [("ch", .field), ("i", .field), ("n", .field)]
    result := wrapPtrTy desc.tagsList.isPtr (.named (dataName desc.tagsList.dataId) [])
    isInline := false
    body := readKeyedTagsBody desc }

/-- Body of `Prog::_ixvm_read_params_<D>()`: reads all seven `VerifyParams` witness
channels (0 = claim, 2 = consts, 4 = blobs, 6 = roles, 1 = trees, 3 = hints, 7 = advice)
and constructs the program's lowered `VerifyParams` record. -/
def readParamsBody (desc : ParamsDesc) : Lower.Expr :=
  letE "claimLen" (.hint .field (litE 0) "ixvm.params.claim_len") <|
  letE "claimS" (callE "IxVMIO::read_byte_stream" [litE 0, litE 0, vE "claimLen"]) <|
  letE "fClaim" (callE (streamToDataByteListName desc.byteListDesc) [vE "claimS"]) <|
  letE "nConsts" (.hint .field (litE 2) "ixvm.params.count") <|
  letE "fConsts" (callE (readKeyedBytesName desc) [litE 2, litE 0, vE "nConsts"]) <|
  letE "nBlobs" (.hint .field (litE 4) "ixvm.params.count") <|
  letE "fBlobs" (callE (readKeyedBytesName desc) [litE 4, litE 0, vE "nBlobs"]) <|
  letE "nRoles" (.hint .field (litE 6) "ixvm.params.count") <|
  letE "fRoles" (callE (readKeyedBytesName desc) [litE 6, litE 0, vE "nRoles"]) <|
  letE "nTrees" (.hint .field (litE 1) "ixvm.params.count") <|
  letE "fTrees" (callE (readKeyedBytesName desc) [litE 1, litE 0, vE "nTrees"]) <|
  letE "nHints" (.hint .field (litE 3) "ixvm.params.count") <|
  letE "fHints" (callE (readKeyedTagsName desc) [litE 3, litE 0, vE "nHints"]) <|
  letE "nAdvice" (.hint .field (litE 7) "ixvm.params.count") <|
  letE "fAdvice" (callE (readKeyedBytesName desc) [litE 7, litE 0, vE "nAdvice"]) <|
  wrapStore desc.params.isPtr
    (.construct (dataName desc.params.dataId) (some []) desc.params.mkCtor
      [wrapStore desc.params.claimNeedsPtr (vE "fClaim"),
       wrapStore desc.params.constsNeedsPtr (vE "fConsts"),
       wrapStore desc.params.blobsNeedsPtr (vE "fBlobs"),
       wrapStore desc.params.rolesNeedsPtr (vE "fRoles"),
       wrapStore desc.params.treesNeedsPtr (vE "fTrees"),
       wrapStore desc.params.hintsNeedsPtr (vE "fHints"),
       wrapStore desc.params.adviceNeedsPtr (vE "fAdvice")])

/-- `Prog::_ixvm_read_params_<D>` function definition. -/
def readParamsFn (desc : ParamsDesc) : Lower.Fn :=
  { name := readParamsName desc
    params := []
    result := wrapPtrTy desc.params.isPtr (.named (dataName desc.params.dataId) [])
    isInline := false
    body := readParamsBody desc }

/-- Body of `IxVM::verify_claim(d0..d15 : Field) -> ()`:
reads `p := readParams()`, range-checks `d0..d15 < 2^32`, invokes `rootFnName(p, u0..u15)`,
asserts the result equals `1`, and returns `()`. -/
def paramsEntryBody (desc : ParamsDesc) (rootFnName : String) : Lower.Expr :=
  letE "p" (callE (readParamsName desc) []) <|
  letE "u0" (callE checkU32Name [vE "d0"]) <|
  letE "u1" (callE checkU32Name [vE "d1"]) <|
  letE "u2" (callE checkU32Name [vE "d2"]) <|
  letE "u3" (callE checkU32Name [vE "d3"]) <|
  letE "u4" (callE checkU32Name [vE "d4"]) <|
  letE "u5" (callE checkU32Name [vE "d5"]) <|
  letE "u6" (callE checkU32Name [vE "d6"]) <|
  letE "u7" (callE checkU32Name [vE "d7"]) <|
  letE "u8" (callE checkU32Name [vE "d8"]) <|
  letE "u9" (callE checkU32Name [vE "d9"]) <|
  letE "u10" (callE checkU32Name [vE "d10"]) <|
  letE "u11" (callE checkU32Name [vE "d11"]) <|
  letE "u12" (callE checkU32Name [vE "d12"]) <|
  letE "u13" (callE checkU32Name [vE "d13"]) <|
  letE "u14" (callE checkU32Name [vE "d14"]) <|
  letE "u15" (callE checkU32Name [vE "d15"]) <|
  letE "r" (callE rootFnName
    [vE "p", vE "u0", vE "u1", vE "u2", vE "u3", vE "u4", vE "u5", vE "u6", vE "u7",
     vE "u8", vE "u9", vE "u10", vE "u11", vE "u12", vE "u13", vE "u14", vE "u15"]) <|
  seqE (.builtin (.assertEq (assertion "IxVM::verify_claim rejected")) [vE "r", litE 1]) <|
  .tuple []

/-- Structured-parameter entry wrapper `Fn`. -/
def paramsEntryFn (desc : ParamsDesc) (entryName rootFnName : String) : Lower.Fn :=
  { name := entryName
    params := paramsEntryParamNames.map fun p => (p, .field)
    result := .tuple []
    isInline := false
    body := paramsEntryBody desc rootFnName }

/-- Body of `Prog::_ixvm_read_params_stream_<D>()`: zero-copy `Bytes::Stream` counterpart of
`readParamsBody` (storing `IxVMIO::read_byte_stream` directly without `streamToDataByteList`). -/
def readParamsStreamBody (desc : ParamsDesc) : Lower.Expr :=
  letE "claimLen" (.hint .field (litE 0) "ixvm.params.claim_len") <|
  letE "fClaim" (callE "IxVMIO::read_byte_stream" [litE 0, litE 0, vE "claimLen"]) <|
  letE "nConsts" (.hint .field (litE 2) "ixvm.params.count") <|
  letE "fConsts" (callE (readKeyedBytesStreamName desc) [litE 2, litE 0, vE "nConsts"]) <|
  letE "nBlobs" (.hint .field (litE 4) "ixvm.params.count") <|
  letE "fBlobs" (callE (readKeyedBytesStreamName desc) [litE 4, litE 0, vE "nBlobs"]) <|
  letE "nRoles" (.hint .field (litE 6) "ixvm.params.count") <|
  letE "fRoles" (callE (readKeyedBytesStreamName desc) [litE 6, litE 0, vE "nRoles"]) <|
  letE "nTrees" (.hint .field (litE 1) "ixvm.params.count") <|
  letE "fTrees" (callE (readKeyedBytesStreamName desc) [litE 1, litE 0, vE "nTrees"]) <|
  letE "nHints" (.hint .field (litE 3) "ixvm.params.count") <|
  letE "fHints" (callE (readKeyedTagsName desc) [litE 3, litE 0, vE "nHints"]) <|
  letE "nAdvice" (.hint .field (litE 7) "ixvm.params.count") <|
  letE "fAdvice" (callE (readKeyedBytesStreamName desc) [litE 7, litE 0, vE "nAdvice"]) <|
  wrapStore desc.params.isPtr
    (.construct (dataName desc.params.dataId) (some []) desc.params.mkCtor
      [wrapStore desc.params.claimNeedsPtr (vE "fClaim"),
       wrapStore desc.params.constsNeedsPtr (vE "fConsts"),
       wrapStore desc.params.blobsNeedsPtr (vE "fBlobs"),
       wrapStore desc.params.rolesNeedsPtr (vE "fRoles"),
       wrapStore desc.params.treesNeedsPtr (vE "fTrees"),
       wrapStore desc.params.hintsNeedsPtr (vE "fHints"),
       wrapStore desc.params.adviceNeedsPtr (vE "fAdvice")])

/-- `Prog::_ixvm_read_params_stream_<D>` function definition. -/
def readParamsStreamFn (desc : ParamsDesc) : Lower.Fn :=
  { name := readParamsStreamName desc
    params := []
    result := wrapPtrTy desc.params.isPtr (.named (dataName desc.params.dataId) [])
    isInline := false
    body := readParamsStreamBody desc }

/-- Zero-copy `Bytes::Stream` counterpart of `paramsEntryBody`. -/
def paramsEntryStreamBody (desc : ParamsDesc) (rootFnName : String) : Lower.Expr :=
  letE "p" (callE (readParamsStreamName desc) []) <|
  letE "u0" (callE checkU32Name [vE "d0"]) <|
  letE "u1" (callE checkU32Name [vE "d1"]) <|
  letE "u2" (callE checkU32Name [vE "d2"]) <|
  letE "u3" (callE checkU32Name [vE "d3"]) <|
  letE "u4" (callE checkU32Name [vE "d4"]) <|
  letE "u5" (callE checkU32Name [vE "d5"]) <|
  letE "u6" (callE checkU32Name [vE "d6"]) <|
  letE "u7" (callE checkU32Name [vE "d7"]) <|
  letE "u8" (callE checkU32Name [vE "d8"]) <|
  letE "u9" (callE checkU32Name [vE "d9"]) <|
  letE "u10" (callE checkU32Name [vE "d10"]) <|
  letE "u11" (callE checkU32Name [vE "d11"]) <|
  letE "u12" (callE checkU32Name [vE "d12"]) <|
  letE "u13" (callE checkU32Name [vE "d13"]) <|
  letE "u14" (callE checkU32Name [vE "d14"]) <|
  letE "u15" (callE checkU32Name [vE "d15"]) <|
  letE "r" (callE rootFnName
    [vE "p", vE "u0", vE "u1", vE "u2", vE "u3", vE "u4", vE "u5", vE "u6", vE "u7",
     vE "u8", vE "u9", vE "u10", vE "u11", vE "u12", vE "u13", vE "u14", vE "u15"]) <|
  seqE (.builtin (.assertEq (assertion "IxVM::verify_claim rejected")) [vE "r", litE 1]) <|
  .tuple []

/-- Zero-copy `Bytes::Stream` structured-parameter entry wrapper `Fn`. -/
def paramsEntryStreamFn (desc : ParamsDesc) (entryName rootFnName : String) : Lower.Fn :=
  { name := entryName
    params := paramsEntryParamNames.map fun p => (p, .field)
    result := .tuple []
    isInline := false
    body := paramsEntryStreamBody desc rootFnName }

/-- All six generated `Prog::` parameter-reader helpers for `desc` (`DataByteList` mode). -/
def paramsReaderFns (desc : ParamsDesc) : List Lower.Fn :=
  [WitnessIO.streamToDataByteListFn desc.byteListDesc,
   checkU32Fn,
   readDigestFn desc,
   readKeyedBytesFn desc,
   readKeyedTagsFn desc,
   readParamsFn desc]

/-- All six `DataByteList` parameter-reader helpers plus `paramsEntryFn`. -/
def paramsEntryWithReaders (desc : ParamsDesc) (entryName : String) (root : FunId) : List Lower.Fn :=
  paramsReaderFns desc ++ [paramsEntryFn desc entryName (funName root)]

/-- Install `paramsEntryFn desc entryName (funName root)` and its six `DataByteList` reader helpers
into a `TypedLower.LoweredProgram`, replacing any existing function of the same name while
preserving all other functions, enums, and `tier`. -/
def installParamsEntry (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) : TypedLower.LoweredProgram :=
  let added := paramsEntryWithReaders desc entryName root
  let addedNames := added.map (·.name)
  let kept := lp.program.functions.filter fun f => !addedNames.contains f.name
  { lp with program := { lp.program with functions := kept ++ added } }

theorem installParamsEntry_tier (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) :
    (installParamsEntry lp desc entryName root).tier = lp.tier := rfl

theorem mem_installParamsEntry_of_not_added {lp : TypedLower.LoweredProgram} {desc : ParamsDesc}
    {entryName : String} {root : FunId} {f : Lower.Fn}
    (hmem : f ∈ lp.program.functions)
    (hnot : ((paramsEntryWithReaders desc entryName root).map (·.name)).contains f.name = false) :
    f ∈ (installParamsEntry lp desc entryName root).program.functions := by
  dsimp only [installParamsEntry]
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, by rw [hnot]; rfl⟩)

theorem paramsEntryFn_mem_installParamsEntry (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) :
    paramsEntryFn desc entryName (funName root) ∈
      (installParamsEntry lp desc entryName root).program.functions := by
  simp [installParamsEntry, paramsEntryWithReaders, paramsReaderFns]

theorem streamToDataByteListFn_mem_installParamsEntry (lp : TypedLower.LoweredProgram)
    (desc : ParamsDesc) (entryName : String) (root : FunId) :
    WitnessIO.streamToDataByteListFn desc.byteListDesc ∈
      (installParamsEntry lp desc entryName root).program.functions := by
  simp [installParamsEntry, paramsEntryWithReaders, paramsReaderFns]

theorem checkU32Fn_mem_installParamsEntry (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) :
    checkU32Fn ∈ (installParamsEntry lp desc entryName root).program.functions := by
  simp [installParamsEntry, paramsEntryWithReaders, paramsReaderFns]

theorem readDigestFn_mem_installParamsEntry (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) :
    readDigestFn desc ∈ (installParamsEntry lp desc entryName root).program.functions := by
  simp [installParamsEntry, paramsEntryWithReaders, paramsReaderFns]

theorem readKeyedBytesFn_mem_installParamsEntry (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) :
    readKeyedBytesFn desc ∈ (installParamsEntry lp desc entryName root).program.functions := by
  simp [installParamsEntry, paramsEntryWithReaders, paramsReaderFns]

theorem readKeyedTagsFn_mem_installParamsEntry (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) :
    readKeyedTagsFn desc ∈ (installParamsEntry lp desc entryName root).program.functions := by
  simp [installParamsEntry, paramsEntryWithReaders, paramsReaderFns]

theorem readParamsFn_mem_installParamsEntry (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) :
    readParamsFn desc ∈ (installParamsEntry lp desc entryName root).program.functions := by
  simp [installParamsEntry, paramsEntryWithReaders, paramsReaderFns]

/-- All five generated `Prog::` parameter-reader helpers for `desc` (zero-copy `Bytes::Stream` mode). -/
def paramsStreamReaderFns (desc : ParamsDesc) : List Lower.Fn :=
  [checkU32Fn,
   readDigestFn desc,
   readKeyedBytesStreamFn desc,
   readKeyedTagsFn desc,
   readParamsStreamFn desc]

/-- All five zero-copy `Bytes::Stream` parameter-reader helpers plus `paramsEntryStreamFn`. -/
def paramsEntryStreamWithReaders (desc : ParamsDesc) (entryName : String) (root : FunId) :
    List Lower.Fn :=
  paramsStreamReaderFns desc ++ [paramsEntryStreamFn desc entryName (funName root)]

/-- Install `paramsEntryStreamFn` and its five zero-copy `Bytes::Stream` reader helpers into a
`TypedLower.LoweredProgram` (for builds where `ByteList → Bytes::Stream` elimination fired). -/
def installParamsStreamEntry (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) : TypedLower.LoweredProgram :=
  let added := paramsEntryStreamWithReaders desc entryName root
  let addedNames := added.map (·.name)
  let kept := lp.program.functions.filter fun f => !addedNames.contains f.name
  { lp with program := { lp.program with functions := kept ++ added } }

theorem installParamsStreamEntry_tier (lp : TypedLower.LoweredProgram) (desc : ParamsDesc)
    (entryName : String) (root : FunId) :
    (installParamsStreamEntry lp desc entryName root).tier = lp.tier := rfl

theorem mem_installParamsStreamEntry_of_not_added {lp : TypedLower.LoweredProgram}
    {desc : ParamsDesc} {entryName : String} {root : FunId} {f : Lower.Fn}
    (hmem : f ∈ lp.program.functions)
    (hnot : ((paramsEntryStreamWithReaders desc entryName root).map (·.name)).contains f.name = false) :
    f ∈ (installParamsStreamEntry lp desc entryName root).program.functions := by
  dsimp only [installParamsStreamEntry]
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, by rw [hnot]; rfl⟩)

/-! ### Plainness (`Lower.isPlainExpr = true`) and Name Qualification -/

private theorem isPlainExpr_wrapStore (b : Bool) (e : Lower.Expr) :
    isPlainExpr (wrapStore b e) = isPlainExpr e := by
  cases b <;> rfl

theorem isPlainExpr_checkU32Body : isPlainExpr checkU32Body = true := rfl

theorem isPlainExpr_readDigestBody (desc : ParamsDesc) :
    isPlainExpr (readDigestBody desc) = true := by
  simp only [readDigestBody, letE, callE, vE, isPlainExpr, isPlainList, isPlainExpr_wrapStore]
  rfl

theorem isPlainExpr_readKeyedBytesBody (desc : ParamsDesc) :
    isPlainExpr (readKeyedBytesBody desc) = true := by
  simp only [readKeyedBytesBody, matchE, letE, callE, vE, litE, addE, subE,
    isPlainExpr, isPlainList, isPlainArms, isPlainExpr_wrapStore]
  rfl

theorem isPlainExpr_readKeyedBytesStreamBody (desc : ParamsDesc) :
    isPlainExpr (readKeyedBytesStreamBody desc) = true := by
  simp only [readKeyedBytesStreamBody, matchE, letE, callE, vE, litE, addE, subE,
    isPlainExpr, isPlainList, isPlainArms, isPlainExpr_wrapStore]
  rfl

theorem isPlainExpr_readKeyedTagsBody (desc : ParamsDesc) :
    isPlainExpr (readKeyedTagsBody desc) = true := by
  simp only [readKeyedTagsBody, matchE, letE, callE, vE, litE, addE, subE,
    isPlainExpr, isPlainList, isPlainArms, isPlainExpr_wrapStore]
  rfl

theorem isPlainExpr_readParamsBody (desc : ParamsDesc) :
    isPlainExpr (readParamsBody desc) = true := by
  simp only [readParamsBody, letE, callE, vE, litE,
    isPlainExpr, isPlainList, isPlainExpr_wrapStore]
  rfl

theorem isPlainExpr_readParamsStreamBody (desc : ParamsDesc) :
    isPlainExpr (readParamsStreamBody desc) = true := by
  simp only [readParamsStreamBody, letE, callE, vE, litE,
    isPlainExpr, isPlainList, isPlainExpr_wrapStore]
  rfl

theorem isPlainExpr_paramsEntryBody (desc : ParamsDesc) (rootFnName : String) :
    isPlainExpr (paramsEntryBody desc rootFnName) = true := rfl

theorem isPlainExpr_paramsEntryStreamBody (desc : ParamsDesc) (rootFnName : String) :
    isPlainExpr (paramsEntryStreamBody desc rootFnName) = true := rfl

private theorem digitChar_ne_colon_pe {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ ':' := by
  have : ∀ x : Fin 10, Nat.digitChar x.1 ≠ ':' := by decide
  exact this ⟨a, ha⟩

private theorem natDigits_no_colon_pe : ∀ n c, c ∈ natDigits n → c ≠ ':' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_colon_pe ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_colon_pe (Nat.mod_lt n (by omega))

private theorem dataName_no_colon (d : Nat) : ∀ c ∈ (dataName d).toList, c ≠ ':' := by
  intro c hc
  simp only [dataName, String.toList_ofList, List.mem_cons] at hc
  rcases hc with rfl | htl
  · decide
  · exact natDigits_no_colon_pe d c htl

theorem hasDoubleColon_dataName (d : Nat) : hasDoubleColon (dataName d).toList = false :=
  hasDoubleColon_false_of_no_colon (dataName_no_colon d)

theorem qualifyName_dataName (d : Nat) : qualifyName (dataName d) = dataQName d := by
  simp only [qualifyName, hasDoubleColon_dataName, Bool.false_eq_true, ↓reduceIte, dataQName]

private theorem hasDoubleColon_append_dataName (pfx : String)
    (hp : ∀ c ∈ pfx.toList, c ≠ ':') (d : Nat) :
    hasDoubleColon (pfx ++ dataName d).toList = false := by
  apply hasDoubleColon_false_of_no_colon
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  rcases hc with h1 | h2
  · exact hp c h1
  · exact dataName_no_colon d c h2

private theorem qualifyName_append_dataName (pfx : String)
    (hp : ∀ c ∈ pfx.toList, c ≠ ':') (d : Nat) :
    qualifyName (pfx ++ dataName d) = qualified (pfx ++ dataName d) := by
  simp only [qualifyName, hasDoubleColon_append_dataName pfx hp d, Bool.false_eq_true, ↓reduceIte]

private theorem qualifyName_checkU32 : qualifyName checkU32Name = qualified checkU32Name := by
  decide

private theorem qualifyName_readDigest (desc : ParamsDesc) :
    qualifyName (readDigestName desc) = qualified (readDigestName desc) :=
  qualifyName_append_dataName "_ixvm_read_digest_" (by simp) desc.digest.dataId

private theorem qualifyName_readKeyedBytes (desc : ParamsDesc) :
    qualifyName (readKeyedBytesName desc) = qualified (readKeyedBytesName desc) :=
  qualifyName_append_dataName "_ixvm_read_keyed_bytes_" (by simp) desc.bytesList.dataId

private theorem qualifyName_readKeyedBytesStream (desc : ParamsDesc) :
    qualifyName (readKeyedBytesStreamName desc) = qualified (readKeyedBytesStreamName desc) :=
  qualifyName_append_dataName "_ixvm_read_keyed_bytes_stream_" (by simp) desc.bytesList.dataId

private theorem qualifyName_readKeyedTags (desc : ParamsDesc) :
    qualifyName (readKeyedTagsName desc) = qualified (readKeyedTagsName desc) :=
  qualifyName_append_dataName "_ixvm_read_keyed_tags_" (by simp) desc.tagsList.dataId

private theorem qualifyName_readParams (desc : ParamsDesc) :
    qualifyName (readParamsName desc) = qualified (readParamsName desc) :=
  qualifyName_append_dataName "_ixvm_read_params_" (by simp) desc.params.dataId

private theorem qualifyName_readParamsStream (desc : ParamsDesc) :
    qualifyName (readParamsStreamName desc) = qualified (readParamsStreamName desc) :=
  qualifyName_append_dataName "_ixvm_read_params_stream_" (by simp) desc.params.dataId

private theorem hasDoubleColon_streamToDataByteList (desc : ParamsDesc) :
    hasDoubleColon (streamToDataByteListName desc.byteListDesc).toList = false :=
  hasDoubleColon_append_dataName "_ixvm_stream_to_" (by simp) desc.bytes.dataId

private theorem qualifyName_streamToDataByteList (desc : ParamsDesc) :
    qualifyName (streamToDataByteListName desc.byteListDesc) =
      qualified (streamToDataByteListName desc.byteListDesc) :=
  qualifyName_append_dataName "_ixvm_stream_to_" (by simp) desc.bytes.dataId

/-! ### `ParamsReadersWorld` and Decidable World Checker -/

section WorldSpec

variable {F : Type} [Field F] [DecidableEq F]

/-- World hypothesis binding all six generated parameter-reader helpers in `world`. -/
structure ParamsReadersWorld (world : World F) (desc : ParamsDesc) : Prop where
  streamToBytes :
    WorldHasFn world (qualified (streamToDataByteListName desc.byteListDesc)) ["s"]
      (qualifyExprF F (streamToDataByteListBody desc.byteListDesc))
  checkU32 :
    WorldHasFn world (qualified checkU32Name) ["x"]
      (qualifyExprF F checkU32Body)
  readDigest :
    WorldHasFn world (qualified (readDigestName desc)) ["ch", "i"]
      (qualifyExprF F (readDigestBody desc))
  readKeyedBytes :
    WorldHasFn world (qualified (readKeyedBytesName desc)) ["ch", "i", "n"]
      (qualifyExprF F (readKeyedBytesBody desc))
  readKeyedTags :
    WorldHasFn world (qualified (readKeyedTagsName desc)) ["ch", "i", "n"]
      (qualifyExprF F (readKeyedTagsBody desc))
  readParams :
    WorldHasFn world (qualified (readParamsName desc)) []
      (qualifyExprF F (readParamsBody desc))

private def checkFnBodyPE (s : Generic.Source F) (nm : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

/-- Executable check that all six generated parameter-reader helpers are bound in `s`
with their exact elaborated bodies. -/
def checkParamsReadersWorld (s : Generic.Source F) (desc : ParamsDesc) : Bool :=
  checkFnBodyPE s (qualified (streamToDataByteListName desc.byteListDesc)) ["s"]
    (qualifyExprF F (streamToDataByteListBody desc.byteListDesc)) &&
  checkFnBodyPE s (qualified checkU32Name) ["x"]
    (qualifyExprF F checkU32Body) &&
  checkFnBodyPE s (qualified (readDigestName desc)) ["ch", "i"]
    (qualifyExprF F (readDigestBody desc)) &&
  checkFnBodyPE s (qualified (readKeyedBytesName desc)) ["ch", "i", "n"]
    (qualifyExprF F (readKeyedBytesBody desc)) &&
  checkFnBodyPE s (qualified (readKeyedTagsName desc)) ["ch", "i", "n"]
    (qualifyExprF F (readKeyedTagsBody desc)) &&
  checkFnBodyPE s (qualified (readParamsName desc)) []
    (qualifyExprF F (readParamsBody desc))

omit [Field F] [DecidableEq F] in
private theorem qualified_head_ne_dollar (nm : String) :
    (qualified nm).toList.head? ≠ some '$' := by
  simp [qualified, moduleName, String.toList_append]

/-- **Soundness of `checkParamsReadersWorld`**: passing the executable check
discharges `ParamsReadersWorld s.world desc`. -/
theorem paramsReadersWorld_of_check {s : Generic.Source F} {desc : ParamsDesc}
    (h : checkParamsReadersWorld s desc = true) :
    ParamsReadersWorld s.world desc := by
  simp only [checkParamsReadersWorld, checkFnBodyPE, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact {
    streamToBytes := worldHasFn_of_check s (qualified_head_ne_dollar _) h1
    checkU32 := worldHasFn_of_check s (qualified_head_ne_dollar _) h2
    readDigest := worldHasFn_of_check s (qualified_head_ne_dollar _) h3
    readKeyedBytes := worldHasFn_of_check s (qualified_head_ne_dollar _) h4
    readKeyedTags := worldHasFn_of_check s (qualified_head_ne_dollar _) h5
    readParams := worldHasFn_of_check s (qualified_head_ne_dollar _) h6 }

/-- Executable check that a 16-word passthrough alias wrapper `aliasName`
(e.g. `"IxVM::verify_claim"`) delegates directly to `targetQName` (e.g. `"Prog::main0"`). -/
def checkParamsAliasEntry (s : Generic.Source F) (aliasName targetQName : String) : Bool :=
  checkFnBodyPE s aliasName paramsEntryParamNames (paramsAliasBodyF F targetQName)

omit [Field F] in
/-- **Soundness of `checkParamsAliasEntry`**: discharges `WorldHasFn` for `aliasName`. -/
theorem paramsAliasEntry_of_check {s : Generic.Source F} {aliasName targetQName : String}
    (hnd : aliasName.toList.head? ≠ some '$')
    (h : checkParamsAliasEntry s aliasName targetQName = true) :
    WorldHasFn s.world aliasName paramsEntryParamNames (paramsAliasBodyF F targetQName) := by
  unfold checkParamsAliasEntry checkFnBodyPE at h
  exact worldHasFn_of_check s hnd h

/-- World hypothesis binding the five generated zero-copy `Bytes::Stream` parameter-reader
helpers in `world` (when `ByteList → Bytes::Stream` elimination fired). -/
structure ParamsStreamReadersWorld (world : World F) (desc : ParamsDesc) : Prop where
  checkU32 :
    WorldHasFn world (qualified checkU32Name) ["x"]
      (qualifyExprF F checkU32Body)
  readDigest :
    WorldHasFn world (qualified (readDigestName desc)) ["ch", "i"]
      (qualifyExprF F (readDigestBody desc))
  readKeyedBytesStream :
    WorldHasFn world (qualified (readKeyedBytesStreamName desc)) ["ch", "i", "n"]
      (qualifyExprF F (readKeyedBytesStreamBody desc))
  readKeyedTags :
    WorldHasFn world (qualified (readKeyedTagsName desc)) ["ch", "i", "n"]
      (qualifyExprF F (readKeyedTagsBody desc))
  readParamsStream :
    WorldHasFn world (qualified (readParamsStreamName desc)) []
      (qualifyExprF F (readParamsStreamBody desc))

/-- Executable check that all five generated zero-copy `Bytes::Stream` parameter-reader helpers
are bound in `s` with their exact elaborated bodies. -/
def checkParamsStreamReadersWorld (s : Generic.Source F) (desc : ParamsDesc) : Bool :=
  checkFnBodyPE s (qualified checkU32Name) ["x"]
    (qualifyExprF F checkU32Body) &&
  checkFnBodyPE s (qualified (readDigestName desc)) ["ch", "i"]
    (qualifyExprF F (readDigestBody desc)) &&
  checkFnBodyPE s (qualified (readKeyedBytesStreamName desc)) ["ch", "i", "n"]
    (qualifyExprF F (readKeyedBytesStreamBody desc)) &&
  checkFnBodyPE s (qualified (readKeyedTagsName desc)) ["ch", "i", "n"]
    (qualifyExprF F (readKeyedTagsBody desc)) &&
  checkFnBodyPE s (qualified (readParamsStreamName desc)) []
    (qualifyExprF F (readParamsStreamBody desc))

/-- **Soundness of `checkParamsStreamReadersWorld`**: discharges `ParamsStreamReadersWorld`. -/
theorem paramsStreamReadersWorld_of_check {s : Generic.Source F} {desc : ParamsDesc}
    (h : checkParamsStreamReadersWorld s desc = true) :
    ParamsStreamReadersWorld s.world desc := by
  simp only [checkParamsStreamReadersWorld, checkFnBodyPE, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact {
    checkU32 := worldHasFn_of_check s (qualified_head_ne_dollar _) h1
    readDigest := worldHasFn_of_check s (qualified_head_ne_dollar _) h2
    readKeyedBytesStream := worldHasFn_of_check s (qualified_head_ne_dollar _) h3
    readKeyedTags := worldHasFn_of_check s (qualified_head_ne_dollar _) h4
    readParamsStream := worldHasFn_of_check s (qualified_head_ne_dollar _) h5 }

end WorldSpec


end IxCC.AiurBackend.ParamsEntry
