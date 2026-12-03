import IxCCAiur.WitnessIO
import IxCCAiur.TypedBackward
import IxCCAiur.TypedClaim
import IxCCAiur.TypedClaimExt
import IxCCAiur.FirPassCompose
import IxCCAiur.IxVM.Wire

/-! # Certified Structured-Parameter Reader & Entry Backward Soundness (`IxCCAiur.ParamsEntrySound`)

Constructs and certifies the generated Formal Aiur entry wrapper and counted
parameter readers for a pure structured-argument verifier
`root(p : VerifyParams, d0..d7 : Nat) -> Nat`:

1. **Pure parameter & digest data model (`VerifyParams`, `DigestWords` helpers)**:
   - `VerifyParams`: the seven witness channels (`claim`, `consts`, `blobs`, `roles`,
     `trees`, `hints`, `advice`) as plain first-order lists over `DigestWords`,
     `List UInt8`, and `Nat`.
   - `DigestWords.toNats`, `DigestWords.toFields`, `DigestWords.allLt32`,
     `VerifyParams.allKeysLt32`, and `VerifyParams.allHintsLt56`.
2. **Parametric lowered-shape descriptor (`ParamsDesc`) & decidable matcher (`ParamsDesc.matches`)**:
   - Captures the exact `Fir.Shape.ShapeCert` data IDs, constructor indices/names,
     and `dataIsPtr` / `dataFieldNeedsPtr` boxing flags for every type former in
     `VerifyParams`, supporting both boxed (`&D<id>`) and unboxed (`D<id>`) layouts
     and both `UInt8` (`.w8`) and `Nat` (`.nat` / `.natLt`) byte-list element shapes.
3. **Generated plain Formal Aiur readers & entry (`Lower.isPlainExpr = true`)**:
   - `checkU32Body` (`_ixvm_check_u32`): self-contained `< 2^32` range check via two
     `UInt8::from_fields` lookups + Horner recomposition (zero extra lookup tables).
   - `readDigestBody` (`_ixvm_read_digest_<D>`): reads and `< 2^32`-validates 8 words.
   - `readKeyedBytesBody` (`_ixvm_read_keyed_bytes_<D>`): counted list reader for
     `List (DigestWords × ByteList)` via `IxVMIO::read_byte_stream` + `streamToDataByteList`.
   - `readKeyedTagsBody` (`_ixvm_read_keyed_tags_<D>`): counted list reader for
     `List (DigestWords × Nat)` via `IxVMIO::read_tag`.
   - `readParamsBody` (`_ixvm_read_params_<D>`): assembles all 7 `VerifyParams` channels.
   - `paramsEntryBody`: reads `p`, checks `d0..d7 < 2^32`, invokes `Prog::f<root>`,
     asserts the result equals `1`, and returns `()`.
   - `ParamsReadersWorld` + decidable `checkParamsReadersWorld` / `paramsReadersWorld_of_check`.
4. **Input-direction `TVR` + `ValsOk` bridges**:
   - Lifts `DataByteListRel`, `DigestWordsRel`, `KeyedBytesPairRel`, `KeyedBytesListRel`,
     `KeyedTagsPairRel`, `KeyedTagsListRel`, and `ParamsRel` into `TypedBackward.TVR`,
     `TypedBackward.TVRs`, and `Fir.Shape.ValsOk` for `firEncParams P desc p :: firEncDigestArgs d`.
5. **Headline backward soundness theorems**:
   - `read_keyed_bytes_sound`, `read_keyed_tags_sound`, `read_params_sound`.
   - `paramsEntry_backward_bounded` (`k ≤ depth + B`), `paramsEntry_backward_bounded_noPtrEq`
     (`k ≤ depth ≤ depth + 1`), `paramsEntry_backward` (unbounded `EvalFn`), and
     `paramsEntry_backward_firChain_bounded` (direct composition with `FirPassCompose`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. Standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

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
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_construct_inv evalExprN_store_inv)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRDataFields TVRs TypedLoweredWorld PtrEqClockBudget coreProgram dummyEnc
   evalExprN_tuple0_inv evalExprN_call1_inv evalExprN_call2_inv evalExprN_match_lit_wild_inv
   typed_backward_sound_bounded typed_backward_sound_bounded_noPtrEq typed_backward_sound
   ptrEqClockBudget_of_wraps_nil)
open IxCC.AiurBackend.WitnessIO
  (ByteStreamRel DataByteListDesc DataByteListRel IxVMIOWorld
   streamToDataByteListName streamToDataByteListBody
   ixvmIo_read_byte_stream_sound ixvmIo_read_tag_sound streamToDataByteList_sound)
open IxCC.AiurBackend.FirPassCompose
  (FirChain typed_backward_sound_firChain_bounded)
open IxCCAiur.IxVM.Wire (DigestWords)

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
inductive layouts in `desc` AND verifies that `root` in `P` takes 9 parameters
`(p : D<params>, d0..d7 : u32-compat Nat)` whose parameter shapes align with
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
    | [shP, s0, s1, s2, s3, s4, s5, s6, s7] =>
      dataShapeOk P cert feat desc.params.dataId shP &&
      u32ShapeOk P cert feat s0 && u32ShapeOk P cert feat s1 &&
      u32ShapeOk P cert feat s2 && u32ShapeOk P cert feat s3 &&
      u32ShapeOk P cert feat s4 && u32ShapeOk P cert feat s5 &&
      u32ShapeOk P cert feat s6 && u32ShapeOk P cert feat s7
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
    | [shP, _, _, _, _, _, _, _, _] => some shP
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

/-- Automatically infer and validate a `ParamsDesc` from `(P, cert, root)` for a 9-argument
`VerifyParams`-taking verifier `root(p, d0..d7) -> Nat`. -/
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

/-- Public parameter names for `IxVM::verify_claim(d0..d7 : Field) -> ()`. -/
def paramsEntryParamNames : List String :=
  ["d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"]

/-- Elaborated body of an 8-word passthrough alias wrapper (`assertOk = false`),
such as `IxVM::verify_claim(d0..d7 : Field) -> () { Prog::main0(d0..d7) }`. -/
def paramsAliasBodyF (F : Type) (targetQName : String) : Aiur.Generic.Expr F :=
  .call targetQName (some []) (paramsEntryParamNames.map fun p => .var p)

theorem isPlainExpr_paramsAliasBodyF (F : Type) (targetQName : String) :
    isPlainExpr (paramsAliasBodyF F targetQName) = true := rfl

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
      letE "keyArr" (.hint (.array .field 32) (.tuple [vE "ch", vE "i"]) "ixvm.params.tagkey") <|
      letE "tag" (callE "IxVMIO::read_tag" [vE "ch", vE "keyArr"]) <|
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

/-- Body of `IxVM::verify_claim(d0..d7 : Field) -> ()`:
reads `p := readParams()`, range-checks `d0..d7 < 2^32`, invokes `rootFnName(p, u0..u7)`,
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
  letE "r" (callE rootFnName
    [vE "p", vE "u0", vE "u1", vE "u2", vE "u3", vE "u4", vE "u5", vE "u6", vE "u7"]) <|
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
  letE "r" (callE rootFnName
    [vE "p", vE "u0", vE "u1", vE "u2", vE "u3", vE "u4", vE "u5", vE "u6", vE "u7"]) <|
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
  qualifyName_append_dataName "_ixvm_read_digest_" (by decide) desc.digest.dataId

private theorem qualifyName_readKeyedBytes (desc : ParamsDesc) :
    qualifyName (readKeyedBytesName desc) = qualified (readKeyedBytesName desc) :=
  qualifyName_append_dataName "_ixvm_read_keyed_bytes_" (by decide) desc.bytesList.dataId

private theorem qualifyName_readKeyedBytesStream (desc : ParamsDesc) :
    qualifyName (readKeyedBytesStreamName desc) = qualified (readKeyedBytesStreamName desc) :=
  qualifyName_append_dataName "_ixvm_read_keyed_bytes_stream_" (by decide) desc.bytesList.dataId

private theorem qualifyName_readKeyedTags (desc : ParamsDesc) :
    qualifyName (readKeyedTagsName desc) = qualified (readKeyedTagsName desc) :=
  qualifyName_append_dataName "_ixvm_read_keyed_tags_" (by decide) desc.tagsList.dataId

private theorem qualifyName_readParams (desc : ParamsDesc) :
    qualifyName (readParamsName desc) = qualified (readParamsName desc) :=
  qualifyName_append_dataName "_ixvm_read_params_" (by decide) desc.params.dataId

private theorem qualifyName_readParamsStream (desc : ParamsDesc) :
    qualifyName (readParamsStreamName desc) = qualified (readParamsStreamName desc) :=
  qualifyName_append_dataName "_ixvm_read_params_stream_" (by decide) desc.params.dataId

private theorem hasDoubleColon_streamToDataByteList (desc : ParamsDesc) :
    hasDoubleColon (streamToDataByteListName desc.byteListDesc).toList = false :=
  hasDoubleColon_append_dataName "_ixvm_stream_to_" (by decide) desc.bytes.dataId

private theorem qualifyName_streamToDataByteList (desc : ParamsDesc) :
    qualifyName (streamToDataByteListName desc.byteListDesc) =
      qualified (streamToDataByteListName desc.byteListDesc) :=
  qualifyName_append_dataName "_ixvm_stream_to_" (by decide) desc.bytes.dataId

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

/-- Executable check that an 8-word passthrough alias wrapper `aliasName`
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

/-! ## Section 5: Heap Value Relations & Input-Direction `TVR` / `ValsOk` Bridges -/

section ValueRelations

variable {F : Type} [Field F]

/-- Uniform boxed/unboxed heap-value relation combinator matching `wrapStore`:
when `boxed = false`, relates `v` directly via `R`; when `boxed = true`,
`v = .ptr inner.type addr` pointing to `h[addr]? = some inner` with `R h a inner`. -/
def BoxedValRel {α : Type} (boxed : Bool) (R : Heap F → α → SourceValue F → Prop)
    (h : Heap F) (a : α) (v : SourceValue F) : Prop :=
  if boxed then
    ∃ addr inner, h[addr]? = some inner ∧ v = .ptr inner.type addr ∧ R h a inner
  else
    R h a v

omit [Field F] in
theorem BoxedValRel.mono {α : Type} {boxed : Bool}
    {R : Heap F → α → SourceValue F → Prop}
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) {a : α} {v : SourceValue F}
    (hr : BoxedValRel boxed R h₁ a v)
    (hMono : ∀ {h₁ h₂ : Heap F} {x v}, Heap.Extends h₁ h₂ → R h₁ x v → R h₂ x v) :
    BoxedValRel boxed R h₂ a v := by
  cases boxed with
  | false => exact hMono ext hr
  | true =>
    obtain ⟨addr, inner, hAt, rfl, hIn⟩ := hr
    exact ⟨addr, inner, ext.getElem?_eq hAt, rfl, hMono ext hIn⟩

/-- Heap representation relation for `DigestWords` at `desc.digest`. -/
def DigestWordsRel (desc : ParamsDesc) (h : Heap F) (d : DigestWords) (v : SourceValue F) : Prop :=
  BoxedValRel desc.digest.isPtr
    (fun _ d' w => w = .construct (dataQName desc.digest.dataId) desc.digest.mkCtor
      ((digestToNats d').map fun n => .field (n : F)))
    h d v

theorem DigestWordsRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {d : DigestWords} {v : SourceValue F} (hr : DigestWordsRel desc h₁ d v) :
    DigestWordsRel desc h₂ d v :=
  BoxedValRel.mono ext hr (fun _ h => h)

/-- Heap representation relation for `DigestWords × List UInt8` at `desc.bytesPair`. -/
def KeyedBytesPairRel (desc : ParamsDesc) (h : Heap F)
    (kb : DigestWords × List UInt8) (v : SourceValue F) : Prop :=
  BoxedValRel desc.bytesPair.isPtr
    (fun h' kb' w => ∃ wk wbs,
      w = .construct (dataQName desc.bytesPair.dataId) desc.bytesPair.mkCtor [wk, wbs] ∧
      BoxedValRel desc.bytesPair.fstNeedsPtr (DigestWordsRel desc) h' kb'.1 wk ∧
      BoxedValRel desc.bytesPair.sndNeedsPtr
        (DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
        h' kb'.2 wbs)
    h kb v

theorem KeyedBytesPairRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {kb : DigestWords × List UInt8} {v : SourceValue F} (hr : KeyedBytesPairRel desc h₁ kb v) :
    KeyedBytesPairRel desc h₂ kb v :=
  BoxedValRel.mono ext hr (fun ext' ⟨wk, wbs, hw, hk, hbs⟩ =>
    ⟨wk, wbs, hw,
      BoxedValRel.mono ext' hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext' hbs (fun e h' => DataByteListRel.mono e h')⟩)

/-- Heap representation relation for `List (DigestWords × List UInt8)` at `desc.bytesList`. -/
def KeyedBytesListRel (desc : ParamsDesc) :
    Heap F → List (DigestWords × List UInt8) → SourceValue F → Prop
  | h, [], v =>
      BoxedValRel desc.bytesList.isPtr
        (fun _ (_ : Unit) w =>
          w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.nilCtor [])
        h () v
  | h, kb :: rest, v =>
      BoxedValRel desc.bytesList.isPtr
        (fun h' (_ : Unit) w => ∃ whd wtl,
          w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whd, wtl] ∧
          BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairRel desc) h' kb whd ∧
          BoxedValRel desc.bytesList.tailNeedsPtr
            (fun h'' (_ : Unit) w'' => KeyedBytesListRel desc h'' rest w'') h' () wtl)
        h () v

theorem KeyedBytesListRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {xs : List (DigestWords × List UInt8)} {v : SourceValue F}
    (hr : KeyedBytesListRel desc h₁ xs v) : KeyedBytesListRel desc h₂ xs v := by
  induction xs generalizing h₁ h₂ v with
  | nil => exact BoxedValRel.mono ext hr (fun _ h => h)
  | cons _ _ ih =>
    exact BoxedValRel.mono ext hr (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
      ⟨whd, wtl, hw,
        BoxedValRel.mono ext' hhd (fun e h' => KeyedBytesPairRel.mono e h'),
        BoxedValRel.mono ext' htl (fun e h' => ih e h')⟩)

/-- Heap representation relation for `DigestWords × Nat` at `desc.tagsPair`. -/
def KeyedTagsPairRel (desc : ParamsDesc) (h : Heap F)
    (kt : DigestWords × Nat) (v : SourceValue F) : Prop :=
  BoxedValRel desc.tagsPair.isPtr
    (fun h' kt' w => ∃ wk wtag,
      w = .construct (dataQName desc.tagsPair.dataId) desc.tagsPair.mkCtor [wk, wtag] ∧
      BoxedValRel desc.tagsPair.fstNeedsPtr (DigestWordsRel desc) h' kt'.1 wk ∧
      BoxedValRel desc.tagsPair.sndNeedsPtr
        (fun _ n w' => w' = .field (n : F)) h' kt'.2 wtag)
    h kt v

theorem KeyedTagsPairRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {kt : DigestWords × Nat} {v : SourceValue F} (hr : KeyedTagsPairRel desc h₁ kt v) :
    KeyedTagsPairRel desc h₂ kt v :=
  BoxedValRel.mono ext hr (fun ext' ⟨wk, wtag, hw, hk, ht⟩ =>
    ⟨wk, wtag, hw,
      BoxedValRel.mono ext' hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext' ht (fun _ h' => h')⟩)

/-- Heap representation relation for `List (DigestWords × Nat)` at `desc.tagsList`. -/
def KeyedTagsListRel (desc : ParamsDesc) :
    Heap F → List (DigestWords × Nat) → SourceValue F → Prop
  | h, [], v =>
      BoxedValRel desc.tagsList.isPtr
        (fun _ (_ : Unit) w =>
          w = .construct (dataQName desc.tagsList.dataId) desc.tagsList.nilCtor [])
        h () v
  | h, kt :: rest, v =>
      BoxedValRel desc.tagsList.isPtr
        (fun h' (_ : Unit) w => ∃ whd wtl,
          w = .construct (dataQName desc.tagsList.dataId) desc.tagsList.consCtor [whd, wtl] ∧
          BoxedValRel desc.tagsList.headNeedsPtr (KeyedTagsPairRel desc) h' kt whd ∧
          BoxedValRel desc.tagsList.tailNeedsPtr
            (fun h'' (_ : Unit) w'' => KeyedTagsListRel desc h'' rest w'') h' () wtl)
        h () v

theorem KeyedTagsListRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {xs : List (DigestWords × Nat)} {v : SourceValue F}
    (hr : KeyedTagsListRel desc h₁ xs v) : KeyedTagsListRel desc h₂ xs v := by
  induction xs generalizing h₁ h₂ v with
  | nil => exact BoxedValRel.mono ext hr (fun _ h => h)
  | cons _ _ ih =>
    exact BoxedValRel.mono ext hr (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
      ⟨whd, wtl, hw,
        BoxedValRel.mono ext' hhd (fun e h' => KeyedTagsPairRel.mono e h'),
        BoxedValRel.mono ext' htl (fun e h' => ih e h')⟩)

/-- Heap representation relation for the 7-field `VerifyParams` record at `desc.params`. -/
def ParamsRel (desc : ParamsDesc) (h : Heap F) (p : VerifyParams) (v : SourceValue F) : Prop :=
  BoxedValRel desc.params.isPtr
    (fun h' p' w => ∃ w0 w1 w2 w3 w4 w5 w6,
      w = .construct (dataQName desc.params.dataId) desc.params.mkCtor
        [w0, w1, w2, w3, w4, w5, w6] ∧
      BoxedValRel desc.params.claimNeedsPtr
        (DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
        h' p'.claim w0 ∧
      BoxedValRel desc.params.constsNeedsPtr (KeyedBytesListRel desc) h' p'.consts w1 ∧
      BoxedValRel desc.params.blobsNeedsPtr (KeyedBytesListRel desc) h' p'.blobs w2 ∧
      BoxedValRel desc.params.rolesNeedsPtr (KeyedBytesListRel desc) h' p'.roles w3 ∧
      BoxedValRel desc.params.treesNeedsPtr (KeyedBytesListRel desc) h' p'.trees w4 ∧
      BoxedValRel desc.params.hintsNeedsPtr (KeyedTagsListRel desc) h' p'.hints w5 ∧
      BoxedValRel desc.params.adviceNeedsPtr (KeyedBytesListRel desc) h' p'.advice w6)
    h p v

/-- Zero-copy `Bytes::Stream` heap relation for `DigestWords × List UInt8` at `desc.bytesPair`. -/
def KeyedBytesPairStreamRel (desc : ParamsDesc) (h : Heap F)
    (kb : DigestWords × List UInt8) (v : SourceValue F) : Prop :=
  BoxedValRel desc.bytesPair.isPtr
    (fun h' kb' w => ∃ wk wbs,
      w = .construct (dataQName desc.bytesPair.dataId) desc.bytesPair.mkCtor [wk, wbs] ∧
      BoxedValRel desc.bytesPair.fstNeedsPtr (DigestWordsRel desc) h' kb'.1 wk ∧
      BoxedValRel desc.bytesPair.sndNeedsPtr ByteStreamRel h' kb'.2 wbs)
    h kb v

theorem KeyedBytesPairStreamRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {kb : DigestWords × List UInt8} {v : SourceValue F} (hr : KeyedBytesPairStreamRel desc h₁ kb v) :
    KeyedBytesPairStreamRel desc h₂ kb v :=
  BoxedValRel.mono ext hr (fun ext' ⟨wk, wbs, hw, hk, hbs⟩ =>
    ⟨wk, wbs, hw,
      BoxedValRel.mono ext' hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext' hbs (fun e h' => ByteStreamRel.mono e h')⟩)

/-- Zero-copy `Bytes::Stream` heap relation for `List (DigestWords × List UInt8)` at `desc.bytesList`. -/
def KeyedBytesListStreamRel (desc : ParamsDesc) :
    Heap F → List (DigestWords × List UInt8) → SourceValue F → Prop
  | h, [], v =>
      BoxedValRel desc.bytesList.isPtr
        (fun _ (_ : Unit) w =>
          w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.nilCtor [])
        h () v
  | h, kb :: rest, v =>
      BoxedValRel desc.bytesList.isPtr
        (fun h' (_ : Unit) w => ∃ whd wtl,
          w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whd, wtl] ∧
          BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairStreamRel desc) h' kb whd ∧
          BoxedValRel desc.bytesList.tailNeedsPtr
            (fun h'' (_ : Unit) w'' => KeyedBytesListStreamRel desc h'' rest w'') h' () wtl)
        h () v

theorem KeyedBytesListStreamRel.mono {desc : ParamsDesc} {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {xs : List (DigestWords × List UInt8)} {v : SourceValue F}
    (hr : KeyedBytesListStreamRel desc h₁ xs v) : KeyedBytesListStreamRel desc h₂ xs v := by
  induction xs generalizing h₁ h₂ v with
  | nil => exact BoxedValRel.mono ext hr (fun _ h => h)
  | cons _ _ ih =>
    exact BoxedValRel.mono ext hr (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
      ⟨whd, wtl, hw,
        BoxedValRel.mono ext' hhd (fun e h' => KeyedBytesPairStreamRel.mono e h'),
        BoxedValRel.mono ext' htl (fun e h' => ih e h')⟩)

/-- Zero-copy `Bytes::Stream` heap relation for `VerifyParams` at `desc.params`. -/
def ParamsStreamRel (desc : ParamsDesc) (h : Heap F) (p : VerifyParams) (v : SourceValue F) : Prop :=
  BoxedValRel desc.params.isPtr
    (fun h' p' w => ∃ w0 w1 w2 w3 w4 w5 w6,
      w = .construct (dataQName desc.params.dataId) desc.params.mkCtor
        [w0, w1, w2, w3, w4, w5, w6] ∧
      BoxedValRel desc.params.claimNeedsPtr ByteStreamRel h' p'.claim w0 ∧
      BoxedValRel desc.params.constsNeedsPtr (KeyedBytesListStreamRel desc) h' p'.consts w1 ∧
      BoxedValRel desc.params.blobsNeedsPtr (KeyedBytesListStreamRel desc) h' p'.blobs w2 ∧
      BoxedValRel desc.params.rolesNeedsPtr (KeyedBytesListStreamRel desc) h' p'.roles w3 ∧
      BoxedValRel desc.params.treesNeedsPtr (KeyedBytesListStreamRel desc) h' p'.trees w4 ∧
      BoxedValRel desc.params.hintsNeedsPtr (KeyedTagsListRel desc) h' p'.hints w5 ∧
      BoxedValRel desc.params.adviceNeedsPtr (KeyedBytesListStreamRel desc) h' p'.advice w6)
    h p v

/-! ### Input-Direction `TVR` + `ValsOk` Bridge Lemmas -/

omit [Field F] in
private theorem ctorFieldsAt?_sound {P : Program} {D : DataDecl CtorKey}
    {idx : Nat} {ctorName : String} {arity : Nat} {fl : List Shape}
    (h : ctorFieldsAt? P D idx ctorName arity = some fl) :
    ∃ entry : Lam.CtorInfo,
      P.ctors[idx]? = some entry ∧
      entry.arity = arity ∧
      ctorNameOf idx entry.key = ctorName ∧
      (entry.key, fl) ∈ D.ctors ∧
      fl.length = arity ∧
      (ctorInfoAt P idx).key = entry.key := by
  unfold ctorFieldsAt? at h
  cases hg : P.ctors[idx]? with
  | none => rw [hg] at h; cases h
  | some entry =>
    rw [hg] at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hf : D.ctors.find? (fun p => p.1 == entry.key) with
      | none => rw [hf] at h; cases h
      | some p =>
        rw [hf] at h
        dsimp only at h
        split at h
        · rename_i hflLen
          simp only [Option.some.injEq] at h
          subst h
          have hmem : p ∈ D.ctors := List.mem_of_find?_eq_some hf
          have hbf := List.find?_some hf
          have hp1 : p.1 = entry.key := beq_iff_eq.mp hbf
          have hpair : (entry.key, p.2) ∈ D.ctors := by
            cases p; simp only at hp1 ⊢; rw [← hp1]; exact hmem
          exact ⟨entry, rfl, hcond.1, hcond.2, hpair, beq_iff_eq.mp hflLen, by
            simp [ctorInfoAt, hg]⟩
        · cases h
    · cases h

theorem tvr_valOk_of_byteShapeOk {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {sh : Shape} {owner : Nat} (hok : byteShapeOk P cert feat sh = true)
    (b : UInt8) :
    TVR P cert feat h (repOf P cert feat sh) (.lit (.nat b.toNat)) (.field (b.toNat : F)) ∧
    ValOk cert dummyEnc sh (.lit (.nat b.toNat)) ∧
    dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false := by
  have hlt256 : b.toNat < 256 := b.toNat_lt
  cases sh with
  | word w =>
    cases w with
    | w8 =>
      simp only [byteShapeOk, decide_eq_true_eq] at hok
      rw [hok]
      exact ⟨.w8 hlt256, .word hlt256, rfl⟩
    | w16 | w32 | w64 => simp [byteShapeOk] at hok
  | nat =>
    simp only [byteShapeOk, decide_eq_true_eq] at hok
    rw [hok]
    refine ⟨.nat ?_, .nat _, rfl⟩
    have : 256 ≤ natLimit := by decide
    omega
  | natLt bound =>
    simp only [byteShapeOk, decide_eq_true_eq] at hok
    rw [hok.2]
    have hle : 256 ≤ natLimit := by decide
    refine ⟨.nat (by omega), .natLt (by omega), rfl⟩
  | any | irr | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ => simp [byteShapeOk] at hok

theorem tvr_valOk_of_u32ShapeOk {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {sh : Shape} {owner : Nat} (hok : u32ShapeOk P cert feat sh = true)
    {n : Nat} (hn : n < 2 ^ 32) :
    TVR P cert feat h (repOf P cert feat sh) (.lit (.nat n)) (.field (n : F)) ∧
    ValOk cert dummyEnc sh (.lit (.nat n)) ∧
    dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false := by
  have hle : 2 ^ 32 ≤ natLimit := by decide
  cases sh with
  | nat =>
    simp only [u32ShapeOk, decide_eq_true_eq] at hok
    rw [hok]
    exact ⟨.nat (by omega), .nat _, rfl⟩
  | natLt bound =>
    simp only [u32ShapeOk, decide_eq_true_eq] at hok
    rw [hok.2]
    exact ⟨.nat (by omega), .natLt (by omega), rfl⟩
  | any | irr | word _ | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [u32ShapeOk] at hok

theorem tvr_valOk_of_u56ShapeOk {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {sh : Shape} {owner : Nat} (hok : u56ShapeOk P cert feat sh = true)
    {n : Nat} (hn : n < natLimit) :
    TVR P cert feat h (repOf P cert feat sh) (.lit (.nat n)) (.field (n : F)) ∧
    ValOk cert dummyEnc sh (.lit (.nat n)) ∧
    dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false := by
  cases sh with
  | nat =>
    simp only [u56ShapeOk, decide_eq_true_eq] at hok
    rw [hok]
    exact ⟨.nat (by omega), .nat _, rfl⟩
  | natLt bound =>
    simp only [u56ShapeOk, decide_eq_true_eq] at hok
    rw [hok.2]
    exact ⟨.nat (by omega), .natLt (by omega), rfl⟩
  | any | irr | word _ | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [u56ShapeOk] at hok

omit [Field F] in
private theorem dataShapeOk_sound {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Nat} {sh : Shape} (h : dataShapeOk P cert feat d sh = true) :
    sh = .data d ∧ repOf P cert feat sh = .data d := by
  simpa only [dataShapeOk, decide_eq_true_eq] using h

private theorem dataByteListRel_val_type {enumName nilCtor consCtor : String}
    {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hr : DataByteListRel enumName nilCtor consCtor h bs v) :
    v.type = .enum enumName := by
  cases hr <;> simp only [Value.type]

private theorem tvr_of_boxed_data {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {d : Nat} {D : DataDecl CtorKey} {c : CtorInfo}
    {fl : List Shape} {idx : Nat} {entry : Lam.CtorInfo}
    {fs : List Fir.Val} {isPtr : Bool} {v : SourceValue F}
    (hPtrEq : dataIsPtr P cert feat d = isPtr)
    (hdata : cert.data? d = some D)
    (hctor : (c.key, fl) ∈ D.ctors)
    (atIdx : P.ctors[idx]? = some entry)
    (keyEq : entry.key = c.key)
    (arityEq : fs.length = entry.arity)
    (flLen : fl.length = entry.arity)
    (hBox : BoxedValRel isPtr (fun h' (_ : Unit) w =>
      ∃ ws, w = .construct (dataQName d) (ctorNameOf idx c.key) ws ∧
        TVRDataFields P cert feat h' d fl fs ws) h () v) :
    TVR P cert feat h (.data d) (.ctor c fs) v := by
  cases isPtr with
  | false =>
    obtain ⟨ws, rfl, hfields⟩ := hBox
    exact .dataVal hPtrEq hdata hctor atIdx keyEq arityEq flLen hfields
  | true =>
    obtain ⟨addr, inner, hAt, rfl, ws, rfl, hfields⟩ := hBox
    simp only [Value.type]
    exact .dataPtrVal hPtrEq hAt hdata hctor atIdx keyEq arityEq flLen hfields

private theorem tvrDataFields_cons_boxed {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {owner : Nat} {sh : Shape} {fl : List Shape}
    {v : Fir.Val} {vs : List Fir.Val} {w : SourceValue F} {ws : List (SourceValue F)}
    {needsPtr : Bool}
    (hPtrEq : dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = needsPtr)
    (hHead : BoxedValRel needsPtr (fun h' v' w' =>
      TVR P cert feat h' (repOf P cert feat sh) v' w') h v w)
    (hTail : TVRDataFields P cert feat h owner fl vs ws) :
    TVRDataFields P cert feat h owner (sh :: fl) (v :: vs) (w :: ws) := by
  cases needsPtr with
  | false => exact .consInline hPtrEq hHead hTail
  | true =>
    obtain ⟨addr, inner, hAt, rfl, hTvr⟩ := hHead
    exact .consPtr hPtrEq hAt hTvr hTail

omit [Field F] in
private theorem boxedValRel_imp {α β : Type} {boxed : Bool}
    {R₁ : Heap F → α → SourceValue F → Prop} {R₂ : Heap F → β → SourceValue F → Prop}
    {h : Heap F} {a : α} {b : β} {v : SourceValue F}
    (hImp : ∀ w, R₁ h a w → R₂ h b w)
    (hr : BoxedValRel boxed R₁ h a v) : BoxedValRel boxed R₂ h b v := by
  cases boxed with
  | false => exact hImp v hr
  | true =>
    obtain ⟨addr, inner, hAt, rfl, hIn⟩ := hr
    exact ⟨addr, inner, hAt, rfl, hImp inner hIn⟩

omit [Field F] in
private theorem extract_valOk_boxed {α : Type} {boxed : Bool} {R : Heap F → α → SourceValue F → Prop}
    {PProp : Prop} {h : Heap F} {a : α} {v : SourceValue F}
    (hImp : ∀ w, R h a w → PProp) (hr : BoxedValRel boxed R h a v) : PProp := by
  cases boxed with
  | false => exact hImp v hr
  | true =>
    obtain ⟨_, inner, _, _, hIn⟩ := hr
    exact hImp inner hIn

/-- **Input-direction byte-list bridge (`DataByteListRel` → `TVR` + `ValOk`)**:
every `DataByteListRel` byte list on heap `h` corresponds to `firEncBytes P desc bs`
under both `TVR (.data desc.bytes.dataId)` and `ValOk (.data desc.bytes.dataId)`. -/
theorem dataByteListRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc} (hOk : checkByteListDesc P cert feat desc.bytes = true)
    {h : Heap F} :
    ∀ {bs : List UInt8} {v : SourceValue F},
      DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor h bs v →
      TVR P cert feat h (.data desc.bytes.dataId) (firEncBytes P desc bs) v ∧
      ValOk cert dummyEnc (.data desc.bytes.dataId) (firEncBytes P desc bs) := by
  unfold checkByteListDesc at hOk
  cases hdata : cert.data? desc.bytes.dataId with
  | none => rw [hdata] at hOk; cases hOk
  | some D =>
    rw [hdata] at hOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
    obtain ⟨⟨hNoPtr, hTailPtr⟩, hCtors⟩ := hOk
    cases hNilF : ctorFieldsAt? P D desc.bytes.idxNil desc.bytes.nilCtor 0 with
    | none => rw [hNilF] at hCtors; cases hCtors
    | some flNil =>
      rw [hNilF] at hCtors
      cases flNil with
      | cons _ _ => cases hCtors
      | nil =>
        cases hConsF : ctorFieldsAt? P D desc.bytes.idxCons desc.bytes.consCtor 2 with
        | none => rw [hConsF] at hCtors; cases hCtors
        | some flCons =>
          rw [hConsF] at hCtors
          rcases flCons with _ | ⟨shHead, _ | ⟨shTail, _ | _⟩⟩
          · cases hCtors
          · cases hCtors
          · simp only [Bool.and_eq_true] at hCtors
            obtain ⟨hHeadOk, hTailShOk⟩ := hCtors
            obtain ⟨hTailShEq, hTailRepEq⟩ := dataShapeOk_sound hTailShOk
            obtain ⟨nilE, atNil, arNil, nmNil, memNil, _, keyNil⟩ := ctorFieldsAt?_sound hNilF
            obtain ⟨consE, atCons, arCons, nmCons, memCons, _, keyCons⟩ := ctorFieldsAt?_sound hConsF
            intro bs v hr
            induction hr with
            | nil =>
              refine ⟨?_, .data hdata (keyNil.symm ▸ memNil) .nil⟩
              rw [← nmNil, ← keyNil]
              exact .dataVal hNoPtr hdata (keyNil.symm ▸ memNil) atNil keyNil.symm
                (by simp [arNil]) (by simp [arNil]) .nil
            | @cons b bs' addr tailVal atAddr hTail ih =>
              obtain ⟨hHeadTvr, hHeadVal, hHeadNoPtr⟩ :=
                tvr_valOk_of_byteShapeOk (owner := desc.bytes.dataId) (h := h) hHeadOk b
              obtain ⟨hTailTvr, hTailVal⟩ := ih
              have hType : tailVal.type = .enum (dataQName desc.bytes.dataId) :=
                dataByteListRel_val_type hTail
              refine ⟨?_, .data hdata (keyCons.symm ▸ memCons)
                (.cons hHeadVal (.cons (hTailShEq ▸ hTailVal) .nil))⟩
              rw [← nmCons, ← keyCons, ← hType]
              exact .dataVal hNoPtr hdata (keyCons.symm ▸ memCons) atCons keyCons.symm
                (by simp [arCons]) (by simp [arCons])
                (.consInline hHeadNoPtr hHeadTvr
                  (.consPtr (by rw [hTailRepEq]; exact hTailPtr) atAddr
                    (by rw [hTailRepEq]; exact hTailTvr) .nil))
          · cases hCtors

/-- **Input-direction `DigestWords` bridge (`DigestWordsRel` → `TVR` + `ValOk`)**. -/
theorem digestWordsRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc} (hOk : checkDigestDesc P cert feat desc.digest = true)
    {h : Heap F} {d : DigestWords} {v : SourceValue F}
    (hLt : digestAllLt32 d) (hr : DigestWordsRel desc h d v) :
    TVR P cert feat h (.data desc.digest.dataId) (firEncDigestVal P desc d) v ∧
    ValOk cert dummyEnc (.data desc.digest.dataId) (firEncDigestVal P desc d) := by
  unfold checkDigestDesc at hOk
  cases hdata : cert.data? desc.digest.dataId with
  | none => rw [hdata] at hOk; cases hOk
  | some D =>
    rw [hdata] at hOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
    obtain ⟨hIsPtr, hCtor⟩ := hOk
    cases hMkF : ctorFieldsAt? P D desc.digest.idxMk desc.digest.mkCtor 8 with
    | none => rw [hMkF] at hCtor; cases hCtor
    | some fl =>
      rw [hMkF] at hCtor
      rcases fl with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · simp only [Bool.and_eq_true] at hCtor
        obtain ⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩ := hCtor
        obtain ⟨mkE, atMk, arMk, nmMk, memMk, _, keyMk⟩ := ctorFieldsAt?_sound hMkF
        obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hLt
        obtain ⟨t0, v0, np0⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs0 hw0
        obtain ⟨t1, v1, np1⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs1 hw1
        obtain ⟨t2, v2, np2⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs2 hw2
        obtain ⟨t3, v3, np3⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs3 hw3
        obtain ⟨t4, v4, np4⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs4 hw4
        obtain ⟨t5, v5, np5⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs5 hw5
        obtain ⟨t6, v6, np6⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs6 hw6
        obtain ⟨t7, v7, np7⟩ := tvr_valOk_of_u32ShapeOk (owner := desc.digest.dataId) (h := h) hs7 hw7
        have hFields : TVRDataFields P cert feat h desc.digest.dataId
            [s0, s1, s2, s3, s4, s5, s6, s7]
            ((digestToNats d).map fun n => .lit (.nat n))
            ((digestToNats d).map fun n => .field (n : F)) :=
          .consInline np0 t0 (.consInline np1 t1 (.consInline np2 t2 (.consInline np3 t3
            (.consInline np4 t4 (.consInline np5 t5 (.consInline np6 t6 (.consInline np7 t7 .nil)))))))
        have hVals : ValsOk cert dummyEnc [s0, s1, s2, s3, s4, s5, s6, s7]
            ((digestToNats d).map fun n => .lit (.nat n)) :=
          .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons v6 (.cons v7 .nil)))))))
        refine ⟨tvr_of_boxed_data hIsPtr hdata (keyMk.symm ▸ memMk) atMk keyMk.symm
          (by simp [digestToNats, arMk]) (by simp [arMk]) ?_,
          .data hdata (keyMk.symm ▸ memMk) hVals⟩
        exact boxedValRel_imp (fun w hw => ⟨_, by rw [← nmMk, ← keyMk] at hw; exact hw, hFields⟩) hr
      · cases hCtor

/-- **Input-direction pair bridge (`KeyedBytesPairRel` → `TVR` + `ValOk`)**. -/
theorem keyedBytesPairRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hBytesOk : checkByteListDesc P cert feat desc.bytes = true)
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hPairOk : checkPairDesc P cert feat desc.bytesPair desc.digest.dataId
      (dataShapeOk P cert feat desc.bytes.dataId) = true)
    {h : Heap F} {kb : DigestWords × List UInt8} {v : SourceValue F}
    (hLt : digestAllLt32 kb.1) (hr : KeyedBytesPairRel desc h kb v) :
    TVR P cert feat h (.data desc.bytesPair.dataId) (firEncBytesPair P desc kb) v ∧
    ValOk cert dummyEnc (.data desc.bytesPair.dataId) (firEncBytesPair P desc kb) := by
  unfold checkPairDesc at hPairOk
  cases hdata : cert.data? desc.bytesPair.dataId with
  | none => rw [hdata] at hPairOk; cases hPairOk
  | some D =>
    rw [hdata] at hPairOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hPairOk
    obtain ⟨hIsPtr, hCtor⟩ := hPairOk
    cases hMkF : ctorFieldsAt? P D desc.bytesPair.idxMk desc.bytesPair.mkCtor 2 with
    | none => rw [hMkF] at hCtor; cases hCtor
    | some fl =>
      rw [hMkF] at hCtor
      rcases fl with _ | ⟨shFst, _ | ⟨shSnd, _ | _⟩⟩
      · cases hCtor
      · cases hCtor
      · simp only [Bool.and_eq_true, beq_iff_eq] at hCtor
        obtain ⟨⟨⟨hFstSh, hSndSh⟩, hFstPtr⟩, hSndPtr⟩ := hCtor
        obtain ⟨hFstEq, hFstRep⟩ := dataShapeOk_sound hFstSh
        obtain ⟨hSndEq, hSndRep⟩ := dataShapeOk_sound hSndSh
        obtain ⟨mkE, atMk, arMk, nmMk, memMk, _, keyMk⟩ := ctorFieldsAt?_sound hMkF
        have hValPair : ValOk cert dummyEnc (.data desc.bytesPair.dataId)
            (firEncBytesPair P desc kb) :=
          extract_valOk_boxed (fun _ ⟨_, _, _, hk, hbs⟩ =>
            .data hdata (keyMk.symm ▸ memMk)
              (.cons (hFstEq ▸ extract_valOk_boxed (fun _ h => (digestWordsRel_to_tvr_valOk hDigOk hLt h).2) hk)
              (.cons (hSndEq ▸ extract_valOk_boxed (fun _ h => (dataByteListRel_to_tvr_valOk hBytesOk h).2) hbs)
              .nil))) hr
        refine ⟨tvr_of_boxed_data hIsPtr hdata (keyMk.symm ▸ memMk) atMk keyMk.symm
          (by simp [arMk]) (by simp [arMk]) ?_, hValPair⟩
        refine boxedValRel_imp (fun w ⟨wk, wbs, hw, hk, hbs⟩ => ?_) hr
        refine ⟨[wk, wbs], by rw [← nmMk, ← keyMk] at hw; exact hw, ?_⟩
        refine tvrDataFields_cons_boxed hFstPtr ?_ (tvrDataFields_cons_boxed hSndPtr ?_ .nil)
        · exact boxedValRel_imp
            (fun wk' hk' => by rw [hFstRep]; exact (digestWordsRel_to_tvr_valOk hDigOk hLt hk').1)
            hk
        · exact boxedValRel_imp
            (fun wbs' hbs' => by rw [hSndRep]; exact (dataByteListRel_to_tvr_valOk hBytesOk hbs').1)
            hbs
      · cases hCtor

/-- **Input-direction keyed-bytes list bridge (`KeyedBytesListRel` → `TVR` + `ValOk`)**. -/
theorem keyedBytesListRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hBytesOk : checkByteListDesc P cert feat desc.bytes = true)
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hPairOk : checkPairDesc P cert feat desc.bytesPair desc.digest.dataId
      (dataShapeOk P cert feat desc.bytes.dataId) = true)
    (hListOk : checkListDesc P cert feat desc.bytesList desc.bytesPair.dataId = true)
    {h : Heap F} :
    ∀ {xs : List (DigestWords × List UInt8)} {v : SourceValue F},
      (∀ x ∈ xs, digestAllLt32 x.1) →
      KeyedBytesListRel desc h xs v →
      TVR P cert feat h (.data desc.bytesList.dataId) (firEncBytesList P desc xs) v ∧
      ValOk cert dummyEnc (.data desc.bytesList.dataId) (firEncBytesList P desc xs) := by
  unfold checkListDesc at hListOk
  cases hdata : cert.data? desc.bytesList.dataId with
  | none => rw [hdata] at hListOk; cases hListOk
  | some D =>
    rw [hdata] at hListOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hListOk
    obtain ⟨hIsPtr, hCtors⟩ := hListOk
    cases hNilF : ctorFieldsAt? P D desc.bytesList.idxNil desc.bytesList.nilCtor 0 with
    | none => rw [hNilF] at hCtors; cases hCtors
    | some flNil =>
      rw [hNilF] at hCtors
      cases flNil with
      | cons _ _ => cases hCtors
      | nil =>
        cases hConsF : ctorFieldsAt? P D desc.bytesList.idxCons desc.bytesList.consCtor 2 with
        | none => rw [hConsF] at hCtors; cases hCtors
        | some flCons =>
          rw [hConsF] at hCtors
          rcases flCons with _ | ⟨shHd, _ | ⟨shTl, _ | _⟩⟩
          · cases hCtors
          · cases hCtors
          · simp only [Bool.and_eq_true, beq_iff_eq] at hCtors
            obtain ⟨⟨⟨hHdSh, hTlSh⟩, hHdPtr⟩, hTlPtr⟩ := hCtors
            obtain ⟨hHdEq, hHdRep⟩ := dataShapeOk_sound hHdSh
            obtain ⟨hTlEq, hTlRep⟩ := dataShapeOk_sound hTlSh
            obtain ⟨nilE, atNil, arNil, nmNil, memNil, _, keyNil⟩ := ctorFieldsAt?_sound hNilF
            obtain ⟨consE, atCons, arCons, nmCons, memCons, _, keyCons⟩ := ctorFieldsAt?_sound hConsF
            intro xs
            induction xs with
            | nil =>
              intro v _ hr
              dsimp only [KeyedBytesListRel] at hr
              refine ⟨tvr_of_boxed_data hIsPtr hdata (keyNil.symm ▸ memNil) atNil keyNil.symm
                (by simp [arNil]) (by simp [arNil]) ?_,
                .data hdata (keyNil.symm ▸ memNil) .nil⟩
              exact boxedValRel_imp
                (fun w hw => ⟨[], by rw [← nmNil, ← keyNil] at hw; exact hw, .nil⟩) hr
            | cons kb rest ih =>
              intro v hLts hr
              have hKbLt : digestAllLt32 kb.1 := hLts kb List.mem_cons_self
              have hRestLt : ∀ x ∈ rest, digestAllLt32 x.1 :=
                fun x hx => hLts x (List.mem_cons_of_mem _ hx)
              dsimp only [KeyedBytesListRel] at hr
              have hPairAndTl :
                  ValOk cert dummyEnc shHd (firEncBytesPair P desc kb) ∧
                  ValOk cert dummyEnc shTl (firEncBytesList P desc rest) :=
                extract_valOk_boxed (fun _ ⟨_, _, _, hhd, htl⟩ =>
                  ⟨hHdEq ▸ extract_valOk_boxed (fun _ h => (keyedBytesPairRel_to_tvr_valOk hBytesOk hDigOk hPairOk hKbLt h).2) hhd,
                   hTlEq ▸ extract_valOk_boxed (fun _ h => (ih hRestLt h).2) htl⟩) hr
              refine ⟨tvr_of_boxed_data hIsPtr hdata (keyCons.symm ▸ memCons) atCons keyCons.symm
                (by simp [arCons]) (by simp [arCons]) ?_,
                .data hdata (keyCons.symm ▸ memCons)
                  (.cons hPairAndTl.1 (.cons hPairAndTl.2 .nil))⟩
              refine boxedValRel_imp (fun w ⟨whd, wtl, hw, hhd, htl⟩ => ?_) hr
              refine ⟨[whd, wtl], by rw [← nmCons, ← keyCons] at hw; exact hw, ?_⟩
              refine tvrDataFields_cons_boxed hHdPtr ?_ (tvrDataFields_cons_boxed hTlPtr ?_ .nil)
              · exact boxedValRel_imp
                  (fun whd' hhd' => by
                    rw [hHdRep]
                    exact (keyedBytesPairRel_to_tvr_valOk hBytesOk hDigOk hPairOk hKbLt hhd').1)
                  hhd
              · exact boxedValRel_imp
                  (fun wtl' htl' => by rw [hTlRep]; exact (ih hRestLt htl').1)
                  htl
          · cases hCtors

/-- **Input-direction tag-pair bridge (`KeyedTagsPairRel` → `TVR` + `ValOk`)**. -/
theorem keyedTagsPairRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hPairOk : checkPairDesc P cert feat desc.tagsPair desc.digest.dataId
      (u56ShapeOk P cert feat) = true)
    {h : Heap F} {kt : DigestWords × Nat} {v : SourceValue F}
    (hLt : digestAllLt32 kt.1) (hTagLt : kt.2 < natLimit)
    (hr : KeyedTagsPairRel desc h kt v) :
    TVR P cert feat h (.data desc.tagsPair.dataId) (firEncTagsPair P desc kt) v ∧
    ValOk cert dummyEnc (.data desc.tagsPair.dataId) (firEncTagsPair P desc kt) := by
  unfold checkPairDesc at hPairOk
  cases hdata : cert.data? desc.tagsPair.dataId with
  | none => rw [hdata] at hPairOk; cases hPairOk
  | some D =>
    rw [hdata] at hPairOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hPairOk
    obtain ⟨hIsPtr, hCtor⟩ := hPairOk
    cases hMkF : ctorFieldsAt? P D desc.tagsPair.idxMk desc.tagsPair.mkCtor 2 with
    | none => rw [hMkF] at hCtor; cases hCtor
    | some fl =>
      rw [hMkF] at hCtor
      rcases fl with _ | ⟨shFst, _ | ⟨shSnd, _ | _⟩⟩
      · cases hCtor
      · cases hCtor
      · simp only [Bool.and_eq_true, beq_iff_eq] at hCtor
        obtain ⟨⟨⟨hFstSh, hSndSh⟩, hFstPtr⟩, hSndPtr⟩ := hCtor
        obtain ⟨hFstEq, hFstRep⟩ := dataShapeOk_sound hFstSh
        obtain ⟨mkE, atMk, arMk, nmMk, memMk, _, keyMk⟩ := ctorFieldsAt?_sound hMkF
        obtain ⟨hTagTvr, hTagVal, _⟩ :=
          tvr_valOk_of_u56ShapeOk (owner := desc.tagsPair.dataId) (h := h) hSndSh hTagLt
        have hValK : ValOk cert dummyEnc shFst (firEncDigestVal P desc kt.1) :=
          hFstEq ▸ extract_valOk_boxed (fun _ ⟨_, _, _, hk, _⟩ =>
            extract_valOk_boxed (fun _ h => (digestWordsRel_to_tvr_valOk hDigOk hLt h).2) hk) hr
        refine ⟨tvr_of_boxed_data hIsPtr hdata (keyMk.symm ▸ memMk) atMk keyMk.symm
          (by simp [arMk]) (by simp [arMk]) ?_,
          .data hdata (keyMk.symm ▸ memMk) (.cons hValK (.cons hTagVal .nil))⟩
        refine boxedValRel_imp (fun w ⟨wk, wtag, hw, hk, htag⟩ => ?_) hr
        refine ⟨[wk, wtag], by rw [← nmMk, ← keyMk] at hw; exact hw, ?_⟩
        refine tvrDataFields_cons_boxed hFstPtr ?_ (tvrDataFields_cons_boxed hSndPtr ?_ .nil)
        · exact boxedValRel_imp
            (fun wk' hk' => by rw [hFstRep]; exact (digestWordsRel_to_tvr_valOk hDigOk hLt hk').1)
            hk
        · exact boxedValRel_imp (fun wtag' hEq => by subst hEq; exact hTagTvr) htag
      · cases hCtor

/-- **Input-direction keyed-tags list bridge (`KeyedTagsListRel` → `TVR` + `ValOk`)**. -/
theorem keyedTagsListRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hPairOk : checkPairDesc P cert feat desc.tagsPair desc.digest.dataId
      (u56ShapeOk P cert feat) = true)
    (hListOk : checkListDesc P cert feat desc.tagsList desc.tagsPair.dataId = true)
    {h : Heap F} :
    ∀ {xs : List (DigestWords × Nat)} {v : SourceValue F},
      (∀ x ∈ xs, digestAllLt32 x.1) →
      (∀ x ∈ xs, x.2 < natLimit) →
      KeyedTagsListRel desc h xs v →
      TVR P cert feat h (.data desc.tagsList.dataId) (firEncTagsList P desc xs) v ∧
      ValOk cert dummyEnc (.data desc.tagsList.dataId) (firEncTagsList P desc xs) := by
  unfold checkListDesc at hListOk
  cases hdata : cert.data? desc.tagsList.dataId with
  | none => rw [hdata] at hListOk; cases hListOk
  | some D =>
    rw [hdata] at hListOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hListOk
    obtain ⟨hIsPtr, hCtors⟩ := hListOk
    cases hNilF : ctorFieldsAt? P D desc.tagsList.idxNil desc.tagsList.nilCtor 0 with
    | none => rw [hNilF] at hCtors; cases hCtors
    | some flNil =>
      rw [hNilF] at hCtors
      cases flNil with
      | cons _ _ => cases hCtors
      | nil =>
        cases hConsF : ctorFieldsAt? P D desc.tagsList.idxCons desc.tagsList.consCtor 2 with
        | none => rw [hConsF] at hCtors; cases hCtors
        | some flCons =>
          rw [hConsF] at hCtors
          rcases flCons with _ | ⟨shHd, _ | ⟨shTl, _ | _⟩⟩
          · cases hCtors
          · cases hCtors
          · simp only [Bool.and_eq_true, beq_iff_eq] at hCtors
            obtain ⟨⟨⟨hHdSh, hTlSh⟩, hHdPtr⟩, hTlPtr⟩ := hCtors
            obtain ⟨hHdEq, hHdRep⟩ := dataShapeOk_sound hHdSh
            obtain ⟨hTlEq, hTlRep⟩ := dataShapeOk_sound hTlSh
            obtain ⟨nilE, atNil, arNil, nmNil, memNil, _, keyNil⟩ := ctorFieldsAt?_sound hNilF
            obtain ⟨consE, atCons, arCons, nmCons, memCons, _, keyCons⟩ := ctorFieldsAt?_sound hConsF
            intro xs
            induction xs with
            | nil =>
              intro v _ _ hr
              dsimp only [KeyedTagsListRel] at hr
              refine ⟨tvr_of_boxed_data hIsPtr hdata (keyNil.symm ▸ memNil) atNil keyNil.symm
                (by simp [arNil]) (by simp [arNil]) ?_,
                .data hdata (keyNil.symm ▸ memNil) .nil⟩
              exact boxedValRel_imp
                (fun w hw => ⟨[], by rw [← nmNil, ← keyNil] at hw; exact hw, .nil⟩) hr
            | cons kt rest ih =>
              intro v hLts hTags hr
              have hKtLt : digestAllLt32 kt.1 := hLts kt List.mem_cons_self
              have hKtTag : kt.2 < natLimit := hTags kt List.mem_cons_self
              have hRestLt : ∀ x ∈ rest, digestAllLt32 x.1 :=
                fun x hx => hLts x (List.mem_cons_of_mem _ hx)
              have hRestTag : ∀ x ∈ rest, x.2 < natLimit :=
                fun x hx => hTags x (List.mem_cons_of_mem _ hx)
              dsimp only [KeyedTagsListRel] at hr
              have hPairAndTl :
                  ValOk cert dummyEnc shHd (firEncTagsPair P desc kt) ∧
                  ValOk cert dummyEnc shTl (firEncTagsList P desc rest) :=
                extract_valOk_boxed (fun _ ⟨_, _, _, hhd, htl⟩ =>
                  ⟨hHdEq ▸ extract_valOk_boxed (fun _ h => (keyedTagsPairRel_to_tvr_valOk hDigOk hPairOk hKtLt hKtTag h).2) hhd,
                   hTlEq ▸ extract_valOk_boxed (fun _ h => (ih hRestLt hRestTag h).2) htl⟩) hr
              refine ⟨tvr_of_boxed_data hIsPtr hdata (keyCons.symm ▸ memCons) atCons keyCons.symm
                (by simp [arCons]) (by simp [arCons]) ?_,
                .data hdata (keyCons.symm ▸ memCons)
                  (.cons hPairAndTl.1 (.cons hPairAndTl.2 .nil))⟩
              refine boxedValRel_imp (fun w ⟨whd, wtl, hw, hhd, htl⟩ => ?_) hr
              refine ⟨[whd, wtl], by rw [← nmCons, ← keyCons] at hw; exact hw, ?_⟩
              refine tvrDataFields_cons_boxed hHdPtr ?_ (tvrDataFields_cons_boxed hTlPtr ?_ .nil)
              · exact boxedValRel_imp
                  (fun whd' hhd' => by
                    rw [hHdRep]
                    exact (keyedTagsPairRel_to_tvr_valOk hDigOk hPairOk hKtLt hKtTag hhd').1)
                  hhd
              · exact boxedValRel_imp
                  (fun wtl' htl' => by rw [hTlRep]; exact (ih hRestLt hRestTag htl').1)
                  htl
          · cases hCtors

/-- **Input-direction `VerifyParams` bridge (`ParamsRel` → `TVR` + `ValOk`)**. -/
theorem paramsRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ParamsDesc}
    (hBytesOk : checkByteListDesc P cert feat desc.bytes = true)
    (hDigOk : checkDigestDesc P cert feat desc.digest = true)
    (hBPairOk : checkPairDesc P cert feat desc.bytesPair desc.digest.dataId
      (dataShapeOk P cert feat desc.bytes.dataId) = true)
    (hBListOk : checkListDesc P cert feat desc.bytesList desc.bytesPair.dataId = true)
    (hTPairOk : checkPairDesc P cert feat desc.tagsPair desc.digest.dataId
      (u56ShapeOk P cert feat) = true)
    (hTListOk : checkListDesc P cert feat desc.tagsList desc.tagsPair.dataId = true)
    (hParamsOk : checkParamsStructDesc P cert feat desc = true)
    {h : Heap F} {p : VerifyParams} {v : SourceValue F}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hr : ParamsRel desc h p v) :
    TVR P cert feat h (.data desc.params.dataId) (firEncParams P desc p) v ∧
    ValOk cert dummyEnc (.data desc.params.dataId) (firEncParams P desc p) := by
  unfold checkParamsStructDesc at hParamsOk
  dsimp only at hParamsOk
  cases hdata : cert.data? desc.params.dataId with
  | none => rw [hdata] at hParamsOk; cases hParamsOk
  | some D =>
    rw [hdata] at hParamsOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hParamsOk
    obtain ⟨hIsPtr, hCtor⟩ := hParamsOk
    cases hMkF : ctorFieldsAt? P D desc.params.idxMk desc.params.mkCtor 7 with
    | none => rw [hMkF] at hCtor; cases hCtor
    | some fl =>
      rw [hMkF] at hCtor
      rcases fl with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | _⟩⟩⟩⟩⟩⟩⟩
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · cases hCtor
      · simp only [Bool.and_eq_true, beq_iff_eq] at hCtor
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩,
          hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩ := hCtor
        obtain ⟨hs0Eq, hs0Rep⟩ := dataShapeOk_sound hs0
        obtain ⟨hs1Eq, hs1Rep⟩ := dataShapeOk_sound hs1
        obtain ⟨hs2Eq, hs2Rep⟩ := dataShapeOk_sound hs2
        obtain ⟨hs3Eq, hs3Rep⟩ := dataShapeOk_sound hs3
        obtain ⟨hs4Eq, hs4Rep⟩ := dataShapeOk_sound hs4
        obtain ⟨hs5Eq, hs5Rep⟩ := dataShapeOk_sound hs5
        obtain ⟨hs6Eq, hs6Rep⟩ := dataShapeOk_sound hs6
        obtain ⟨mkE, atMk, arMk, nmMk, memMk, _, keyMk⟩ := ctorFieldsAt?_sound hMkF
        obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩ := hKeys
        have hVals : ValsOk cert dummyEnc [s0, s1, s2, s3, s4, s5, s6]
            [firEncBytes P desc p.claim, firEncBytesList P desc p.consts,
             firEncBytesList P desc p.blobs, firEncBytesList P desc p.roles,
             firEncBytesList P desc p.trees, firEncTagsList P desc p.hints,
             firEncBytesList P desc p.advice] :=
          extract_valOk_boxed (fun _ ⟨_, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6⟩ =>
            .cons (hs0Eq ▸ extract_valOk_boxed (fun _ hb => (dataByteListRel_to_tvr_valOk hBytesOk hb).2) h0)
            (.cons (hs1Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk1 hb).2) h1)
            (.cons (hs2Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk2 hb).2) h2)
            (.cons (hs3Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk3 hb).2) h3)
            (.cons (hs4Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk4 hb).2) h4)
            (.cons (hs5Eq ▸ extract_valOk_boxed (fun _ hb => (keyedTagsListRel_to_tvr_valOk hDigOk hTPairOk hTListOk hk5 hHints hb).2) h5)
            (.cons (hs6Eq ▸ extract_valOk_boxed (fun _ hb => (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk6 hb).2) h6)
            .nil))))))) hr
        refine ⟨tvr_of_boxed_data hIsPtr hdata (keyMk.symm ▸ memMk) atMk keyMk.symm
          (by simp [arMk]) (by simp [arMk]) ?_,
          .data hdata (keyMk.symm ▸ memMk) hVals⟩
        refine boxedValRel_imp (fun w ⟨w0, w1, w2, w3, w4, w5, w6, hw, h0, h1, h2, h3, h4, h5, h6⟩ => ?_) hr
        refine ⟨[w0, w1, w2, w3, w4, w5, w6], by rw [← nmMk, ← keyMk] at hw; exact hw, ?_⟩
        exact tvrDataFields_cons_boxed hp0
          (boxedValRel_imp (fun _ hb => by rw [hs0Rep]; exact (dataByteListRel_to_tvr_valOk hBytesOk hb).1) h0)
          (tvrDataFields_cons_boxed hp1
            (boxedValRel_imp (fun _ hb => by rw [hs1Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk1 hb).1) h1)
            (tvrDataFields_cons_boxed hp2
              (boxedValRel_imp (fun _ hb => by rw [hs2Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk2 hb).1) h2)
              (tvrDataFields_cons_boxed hp3
                (boxedValRel_imp (fun _ hb => by rw [hs3Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk3 hb).1) h3)
                (tvrDataFields_cons_boxed hp4
                  (boxedValRel_imp (fun _ hb => by rw [hs4Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk4 hb).1) h4)
                  (tvrDataFields_cons_boxed hp5
                    (boxedValRel_imp (fun _ hb => by rw [hs5Rep]; exact (keyedTagsListRel_to_tvr_valOk hDigOk hTPairOk hTListOk hk5 hHints hb).1) h5)
                    (tvrDataFields_cons_boxed hp6
                      (boxedValRel_imp (fun _ hb => by rw [hs6Rep]; exact (keyedBytesListRel_to_tvr_valOk hBytesOk hDigOk hBPairOk hBListOk hk6 hb).1) h6)
                      .nil))))))
      · cases hCtor

/-- **Full 9-argument entry bridge**: from `desc.matches P cert root = true`,
`ParamsRel desc h p vp`, and `digestAllLt32 d`, constructs BOTH `TVRs` and `ValsOk`
for `firEncParams P desc p :: firEncDigestArgs d`, plus confirms the root's return
representation satisfies `isFieldNat = true`. -/
theorem paramsAndDigest_to_tvrs_valsOk {P : Program} {cert : ShapeCert}
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd)
    {desc : ParamsDesc} (hdesc : desc.matches P cert root = true)
    {h : Heap F} {p : VerifyParams} {vp : SourceValue F} {d : DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hParams : ParamsRel desc h p vp) (hDig : digestAllLt32 d) :
    TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun x => repOf P cert (scanFeatures P) ((cert.fn root).var x))
      (firEncParams P desc p :: firEncDigestArgs d)
      (vp :: (digestToFields (F := F) d).map .field) ∧
    ValsOk cert dummyEnc (cert.fn root).params
      (firEncParams P desc p :: firEncDigestArgs d) ∧
    (repOf P cert (scanFeatures P) (cert.fn root).ret).isFieldNat = true := by
  unfold ParamsDesc.matches at hdesc
  dsimp only at hdesc
  rw [hfun] at hdesc
  simp only [Bool.and_eq_true, beq_iff_eq] at hdesc
  obtain ⟨⟨⟨⟨⟨⟨⟨hBytes, hDigD⟩, hBPair⟩, hBList⟩, hTPair⟩, hTList⟩, hPStruct⟩,
    ⟨hVarEq, hRetFn⟩, hParamMatch⟩ := hdesc
  have hMapEq : ((fd.params.map Prod.fst).map fun x =>
      repOf P cert (scanFeatures P) ((cert.fn root).var x)) =
      (cert.fn root).params.map (repOf P cert (scanFeatures P)) := by
    rw [← hVarEq]
    simp only [List.map_map]
    rfl
  rw [hMapEq]
  cases hpList : (cert.fn root).params with
  | nil => rw [hpList] at hParamMatch; cases hParamMatch
  | cons shP rest0 =>
    rw [hpList] at hParamMatch
    rcases rest0 with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · cases hParamMatch
    · simp only [Bool.and_eq_true] at hParamMatch
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hshP, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩ := hParamMatch
      obtain ⟨hshPEq, hshPRep⟩ := dataShapeOk_sound hshP
      obtain ⟨hPTvr, hPVal⟩ :=
        paramsRel_to_tvr_valOk hBytes hDigD hBPair hBList hTPair hTList hPStruct hKeys hHints hParams
      obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hDig
      obtain ⟨t0, v0, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs0 hw0
      obtain ⟨t1, v1, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs1 hw1
      obtain ⟨t2, v2, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs2 hw2
      obtain ⟨t3, v3, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs3 hw3
      obtain ⟨t4, v4, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs4 hw4
      obtain ⟨t5, v5, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs5 hw5
      obtain ⟨t6, v6, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs6 hw6
      obtain ⟨t7, v7, _⟩ := tvr_valOk_of_u32ShapeOk (owner := 0) (h := h) hs7 hw7
      refine ⟨?_, ?_, hRetFn⟩
      · simp only [List.map_cons, List.map_nil, firEncDigestArgs, digestToFields, digestToNats]
        exact .cons (hshPRep.symm ▸ hPTvr)
          (.cons t0 (.cons t1 (.cons t2 (.cons t3 (.cons t4 (.cons t5 (.cons t6 (.cons t7 .nil))))))))
      · simp only [firEncDigestArgs, digestToNats, List.map_cons, List.map_nil]
        exact .cons (hshPEq.symm ▸ hPVal)
          (.cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons v6 (.cons v7 .nil))))))))
    · cases hParamMatch

end ValueRelations

/-! ## Section 6: Operational Soundness of Generated Readers & Entry Wrapper -/

section ReaderSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Small Self-Contained `EvalExprN` Inversion Lemmas -/

private theorem evalExprN_binary_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {op : BinOp} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.binary op e1 e2) h r h') :
    ∃ v1 v2 hm,
      EvalExprN world d types locals e1 h v1 hm ∧
      EvalExprN world d types locals e2 hm v2 h' ∧
      evalBinOp op v1 v2 = .ok r := by
  cases ev with | binary h1 h2 hop => exact ⟨_, _, _, h1, h2, hop⟩

private theorem evalExprN_assertEq_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {a : Aiur.Assertion} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.builtin (.assertEq a) [e1, e2]) h r h') :
    ∃ v hm,
      EvalExprN world d types locals e1 h v hm ∧
      EvalExprN world d types locals e2 hm v h' ∧
      r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons ev1 t1 =>
    cases t1 with | cons ev2 t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, hEq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
    subst hEq
    exact ⟨_, _, ev1, ev2, rfl⟩

private theorem evalExprN_let_array8_wild4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3,
                          .wildcard, .wildcard, .wildcard, .wildcard]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExprN world d types
        ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x0, .bind x1]) e b) h r h') :
    ∃ v0 v1 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1]) hm ∧
      EvalExprN world d types ((x0, v0) :: (x1, v1) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_tuple8_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x0, .bind x1, .bind x2, .bind x3,
                          .bind x4, .bind x5, .bind x6, .bind x7]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExprN world d types
        ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) ::
         (x4, v4) :: (x5, v5) :: (x6, v6) :: (x7, v7) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_hint_var_heap {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {ty : Aiur.Generic.Ty} {x ch : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.hint ty (.var x) ch) h r h') : h' = h := by
  cases ev with
  | hint evK _ => exact (evalExprN_var_inv evK).2

private theorem evalExprN_hint_lit_heap {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {ty : Aiur.Generic.Ty} {k : F} {ch : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.hint ty (.literal k) ch) h r h') : h' = h := by
  cases ev with
  | hint evK _ => exact (evalExprN_literal_inv evK).2

private theorem evalExprN_hint_tuple2_var_heap {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {ty : Aiur.Generic.Ty} {x y ch : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.hint ty (.tuple [.var x, .var y]) ch) h r h') :
    h' = h := by
  cases ev with
  | hint evK _ =>
    cases evK with
    | tuple hargs =>
      cases hargs with | cons ev1 t1 =>
      cases t1 with | cons ev2 t2 =>
      cases t2
      have h1 := (evalExprN_var_inv ev1).2
      have h2 := (evalExprN_var_inv ev2).2
      exact h2.trans h1

private theorem evalExprN_call0_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) []) h r h') :
    ∃ d', d' < d ∧ EvalFnN world d' name [] h r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs
  exact ⟨d', hlt, hcal⟩

private theorem evalExprN_call3_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0, e1, e2]) h r h') :
    ∃ d' v0 v1 v2 h1 h2 h3, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalFnN world d' name [v0, v1, v2] h3 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ev0 t0 =>
  cases t0 with | cons ev1 t1 =>
  cases t1 with | cons ev2 t2 =>
  cases t2
  exact ⟨d', _, _, _, _, _, _, hlt, ev0, ev1, ev2, hcal⟩

private theorem evalExprN_call8_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.call name (some []) [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7 h8, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h4 ∧
      EvalExprN world d [] locals e4 h4 v4 h5 ∧
      EvalExprN world d [] locals e5 h5 v5 h6 ∧
      EvalExprN world d [] locals e6 h6 v6 h7 ∧
      EvalExprN world d [] locals e7 h7 v7 h8 ∧
      EvalFnN world d' name [v0, v1, v2, v3, v4, v5, v6, v7] h8 r h' := by
  obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ev0 t0 =>
  cases t0 with | cons ev1 t1 =>
  cases t1 with | cons ev2 t2 =>
  cases t2 with | cons ev3 t3 =>
  cases t3 with | cons ev4 t4 =>
  cases t4 with | cons ev5 t5 =>
  cases t5 with | cons ev6 t6 =>
  cases t6 with | cons ev7 t7 =>
  cases t7
  exact ⟨d', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, hcal⟩

private theorem evalExprN_call9_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 e5 e6 e7 e8 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.call name (some []) [e0, e1, e2, e3, e4, e5, e6, e7, e8]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 v5 v6 v7 v8 h1 h2 h3 h4 h5 h6 h7 h8 h9, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h4 ∧
      EvalExprN world d [] locals e4 h4 v4 h5 ∧
      EvalExprN world d [] locals e5 h5 v5 h6 ∧
      EvalExprN world d [] locals e6 h6 v6 h7 ∧
      EvalExprN world d [] locals e7 h7 v7 h8 ∧
      EvalExprN world d [] locals e8 h8 v8 h9 ∧
      EvalFnN world d' name [v0, v1, v2, v3, v4, v5, v6, v7, v8] h9 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ev0 t0 =>
  cases t0 with | cons ev1 t1 =>
  cases t1 with | cons ev2 t2 =>
  cases t2 with | cons ev3 t3 =>
  cases t3 with | cons ev4 t4 =>
  cases t4 with | cons ev5 t5 =>
  cases t5 with | cons ev6 t6 =>
  cases t6 with | cons ev7 t7 =>
  cases t7 with | cons ev8 t8 =>
  cases t8
  exact ⟨d', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, hcal⟩

private theorem evalExprN_wrapStore_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {boxed : Bool} {e : Lower.Expr}
    {h h' : Heap F} {r : SourceValue F}
    {α : Type} {a : α} {R : Heap F → α → SourceValue F → Prop}
    (hMono : ∀ {h₁ h₂ : Heap F} {x v}, Heap.Extends h₁ h₂ → R h₁ x v → R h₂ x v)
    (hInner : ∀ v hm, EvalExprN world d [] locals (qualifyExprF F e) h v hm →
      Heap.Extends h hm ∧ R hm a v)
    (ev : EvalExprN world d [] locals (qualifyExprF F (wrapStore boxed e)) h r h') :
    Heap.Extends h h' ∧ BoxedValRel boxed R h' a r := by
  cases boxed with
  | false => exact hInner r h' ev
  | true =>
    simp only [wrapStore, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨v, hm, evIn, rfl, rfl⟩ := evalExprN_store_inv ev
    obtain ⟨ext, hr⟩ := hInner v hm evIn
    have hSnoc : Heap.Extends hm (hm ++ [v]) := Heap.Extends.snoc hm v
    have hAt : (hm ++ [v])[hm.length]? = some v := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    exact ⟨ext.trans hSnoc, hm.length, v, hAt, rfl, hMono hSnoc hr⟩

private theorem evalExprN_wrapStore_var_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {boxed : Bool} {x : String}
    {h h' : Heap F} {r v : SourceValue F}
    {α : Type} {a : α} {R : Heap F → α → SourceValue F → Prop}
    (ev : EvalExprN world d [] locals (qualifyExprF F (wrapStore boxed (vE x))) h r h')
    (hRel : R h a v)
    (hMono : ∀ {h₁ h₂ : Heap F} {y w}, Heap.Extends h₁ h₂ → R h₁ y w → R h₂ y w)
    (hFind : locals.find? (·.1 == x) = some (x, v)) :
    Heap.Extends h h' ∧ BoxedValRel boxed R h' a r :=
  evalExprN_wrapStore_inv hMono (fun _ _ evV => by
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
    rw [hFind] at hl
    injection hl with hp; injection hp with _ hvEq; subst hvEq
    exact ⟨Heap.Extends.refl _, hRel⟩) ev

/-! ### `checkU32` Soundness -/

/-- The checked range function preserves the heap and returns its UInt32 input.
Its contract is independent of how the enclosing program reads witnesses. -/
theorem checkU32_sound_N_core {world : World F} (hix : IxVMIOWorld world)
    (hU32 : WorldHasFn world (qualified checkU32Name) ["x"] (qualifyExprF F checkU32Body))
    {d : Nat} {vx r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified checkU32Name) [vx] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 32 ∧ vx = .field (n : F) ∧ r = .field (n : F) := by
  have hPlain : isPlainExpr (qualifyExprF F checkU32Body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_checkU32Body
  obtain ⟨_, body⟩ := evalFnN_plain_inv hU32 hPlain ev
  simp only [checkU32Body, seqE, letE, callE, vE, litE, addE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right] at body
  have hqU8 : qualifyName "UInt8::from_fields" = "UInt8::from_fields" := by decide
  rw [hqU8] at body
  obtain ⟨vb0, vb1, vb2, vb3, _, _, _, _, h1, evHint, body1⟩ :=
    evalExprN_let_array8_wild4_inv body
  have hh1 : h1 = h := evalExprN_hint_var_heap evHint
  subst h1
  -- Pair 0: b0, b1
  obtain ⟨_, h2, evC01, body2⟩ := evalExprN_let_wildcard_inv body1
  obtain ⟨_, _, _, _, _, _, e0, e1, hcal01⟩ := evalExprN_call2_inv evC01
  obtain ⟨hl0, rfl⟩ := evalExprN_var_inv e0; simp at hl0; subst hl0
  obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1; simp at hl1; subst hl1
  obtain ⟨_, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ :=
    hix.bytes.u8_from_fields _ _ _ _ _ hcal01.toEvalFn
  -- Pair 1: b2, b3
  obtain ⟨_, h3, evC23, body3⟩ := evalExprN_let_wildcard_inv body2
  obtain ⟨_, _, _, _, _, _, e2, e3, hcal23⟩ := evalExprN_call2_inv evC23
  obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2; simp at hl2; subst hl2
  obtain ⟨hl3, rfl⟩ := evalExprN_var_inv e3; simp at hl3; subst hl3
  obtain ⟨_, rfl, a2, a3, ha2, ha3, rfl, rfl⟩ :=
    hix.bytes.u8_from_fields _ _ _ _ _ hcal23.toEvalFn
  -- Horner recomposition `rec`
  obtain ⟨vRec, h4, evRec, body4⟩ := evalExprN_let_bind_inv body3
  obtain ⟨_, _, _, er0, em0, hopA0⟩ := evalExprN_binary_inv evRec
  obtain ⟨hlr0, rfl⟩ := evalExprN_var_inv er0; simp at hlr0; subst hlr0
  obtain ⟨_, _, _, el256_0, ea1, hopM0⟩ := evalExprN_binary_inv em0
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el256_0
  obtain ⟨_, _, _, er1, em1, hopA1⟩ := evalExprN_binary_inv ea1
  obtain ⟨hlr1, rfl⟩ := evalExprN_var_inv er1; simp at hlr1; subst hlr1
  obtain ⟨_, _, _, el256_1, ea2, hopM1⟩ := evalExprN_binary_inv em1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el256_1
  obtain ⟨_, _, _, er2, em2, hopA2⟩ := evalExprN_binary_inv ea2
  obtain ⟨hlr2, rfl⟩ := evalExprN_var_inv er2; simp at hlr2; subst hlr2
  obtain ⟨_, _, _, el256_2, er3, hopM2⟩ := evalExprN_binary_inv em2
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el256_2
  obtain ⟨hlr3, rfl⟩ := evalExprN_var_inv er3; simp at hlr3; subst hlr3
  simp only [evalBinOp, Except.ok.injEq] at hopM2; subst hopM2
  simp only [evalBinOp, Except.ok.injEq] at hopA2; subst hopA2
  simp only [evalBinOp, Except.ok.injEq] at hopM1; subst hopM1
  simp only [evalBinOp, Except.ok.injEq] at hopA1; subst hopA1
  simp only [evalBinOp, Except.ok.injEq] at hopM0; subst hopM0
  simp only [evalBinOp, Except.ok.injEq] at hopA0; subst hopA0
  -- Assert rec = x and return x
  obtain ⟨_, h5, evA, evRet⟩ := evalExprN_let_wildcard_inv body4
  obtain ⟨vEq, _, eRecV, eXV, _⟩ := evalExprN_assertEq_inv evA
  obtain ⟨hlRec, rfl⟩ := evalExprN_var_inv eRecV; simp at hlRec; subst hlRec
  obtain ⟨hlX, rfl⟩ := evalExprN_var_inv eXV; simp at hlX
  obtain ⟨hlRet, rfl⟩ := evalExprN_var_inv evRet; simp at hlRet
  refine ⟨rfl, a0 + 256 * (a1 + 256 * (a2 + 256 * a3)), by omega, ?_, ?_⟩
  · rw [hlX]; congr 1; push_cast; ring
  · rw [← hlRet, hlX]; congr 1; push_cast; ring

/-- **Soundness of `Prog::_ixvm_check_u32` (depth-indexed)**: leaves the heap unchanged
and certifies that the argument and return value are identical field elements `< 2^32`. -/
theorem checkU32_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {d : Nat} {vx r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified checkU32Name) [vx] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 32 ∧ vx = .field (n : F) ∧ r = .field (n : F) :=
  checkU32_sound_N_core hix hrw.checkU32 ev

/-! ### `readDigest` Soundness -/

private theorem read_digest_sound_N_core {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc}
    (hU32 : WorldHasFn world (qualified checkU32Name) ["x"] (qualifyExprF F checkU32Body))
    (hDig : WorldHasFn world (qualified (readDigestName desc)) ["ch", "i"]
      (qualifyExprF F (readDigestBody desc)))
    {d : Nat} {vch vi r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified (readDigestName desc)) [vch, vi] h r h') :
    Heap.Extends h h' ∧ ∃ dig : DigestWords, digestAllLt32 dig ∧ DigestWordsRel desc h' dig r := by
  have hPlain : isPlainExpr (qualifyExprF F (readDigestBody desc)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readDigestBody desc
  obtain ⟨_, body⟩ := evalFnN_plain_inv hDig hPlain ev
  simp only [readDigestBody, letE, callE, vE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_checkU32] at body
  obtain ⟨vw0, vw1, vw2, vw3, vw4, vw5, vw6, vw7, h1, evHint, b0⟩ :=
    evalExprN_let_tuple8_inv body
  have hh1 : h1 = h := evalExprN_hint_tuple2_var_heap evHint
  subst h1
  -- Check u0..u7
  obtain ⟨vu0, h2, ev0, b1⟩ := evalExprN_let_bind_inv b0
  obtain ⟨_, _, hm0, _, e0, fc0⟩ := evalExprN_call1_inv ev0
  obtain ⟨hl0, hh0a⟩ := evalExprN_var_inv e0; subst hm0; simp at hl0; subst hl0
  obtain ⟨hh0b, n0, hn0, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc0; subst h2
  obtain ⟨vu1, h3, ev1, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, hm1, _, e1, fc1⟩ := evalExprN_call1_inv ev1
  obtain ⟨hl1, hh1a⟩ := evalExprN_var_inv e1; subst hm1; simp at hl1; subst hl1
  obtain ⟨hh1b, n1, hn1, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc1; subst h3
  obtain ⟨vu2, h4, ev2, b3⟩ := evalExprN_let_bind_inv b2
  obtain ⟨_, _, hm2, _, e2, fc2⟩ := evalExprN_call1_inv ev2
  obtain ⟨hl2, hh2a⟩ := evalExprN_var_inv e2; subst hm2; simp at hl2; subst hl2
  obtain ⟨hh2b, n2, hn2, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc2; subst h4
  obtain ⟨vu3, h5, ev3, b4⟩ := evalExprN_let_bind_inv b3
  obtain ⟨_, _, hm3, _, e3, fc3⟩ := evalExprN_call1_inv ev3
  obtain ⟨hl3, hh3a⟩ := evalExprN_var_inv e3; subst hm3; simp at hl3; subst hl3
  obtain ⟨hh3b, n3, hn3, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc3; subst h5
  obtain ⟨vu4, h6, ev4, b5⟩ := evalExprN_let_bind_inv b4
  obtain ⟨_, _, hm4, _, e4, fc4⟩ := evalExprN_call1_inv ev4
  obtain ⟨hl4, hh4a⟩ := evalExprN_var_inv e4; subst hm4; simp at hl4; subst hl4
  obtain ⟨hh4b, n4, hn4, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc4; subst h6
  obtain ⟨vu5, h7, ev5, b6⟩ := evalExprN_let_bind_inv b5
  obtain ⟨_, _, hm5, _, e5, fc5⟩ := evalExprN_call1_inv ev5
  obtain ⟨hl5, hh5a⟩ := evalExprN_var_inv e5; subst hm5; simp at hl5; subst hl5
  obtain ⟨hh5b, n5, hn5, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc5; subst h7
  obtain ⟨vu6, h8, ev6, b7⟩ := evalExprN_let_bind_inv b6
  obtain ⟨_, _, hm6, _, e6, fc6⟩ := evalExprN_call1_inv ev6
  obtain ⟨hl6, hh6a⟩ := evalExprN_var_inv e6; subst hm6; simp at hl6; subst hl6
  obtain ⟨hh6b, n6, hn6, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc6; subst h8
  obtain ⟨vu7, h9, ev7, b8⟩ := evalExprN_let_bind_inv b7
  obtain ⟨_, _, hm7, _, e7, fc7⟩ := evalExprN_call1_inv ev7
  obtain ⟨hl7, hh7a⟩ := evalExprN_var_inv e7; subst hm7; simp at hl7; subst hl7
  obtain ⟨hh7b, n7, hn7, _, rfl⟩ := checkU32_sound_N_core hix hU32 fc7; subst h9
  let dig : DigestWords := { w0 := n0, w1 := n1, w2 := n2, w3 := n3,
                             w4 := n4, w5 := n5, w6 := n6, w7 := n7 }
  have hExtRel : Heap.Extends h h' ∧ DigestWordsRel desc h' dig r := by
    have b8' : EvalExprN world d []
        ([("u7", .field (n7 : F)), ("u6", .field (n6 : F)), ("u5", .field (n5 : F)),
          ("u4", .field (n4 : F)), ("u3", .field (n3 : F)), ("u2", .field (n2 : F)),
          ("u1", .field (n1 : F)), ("u0", .field (n0 : F)),
          ("w0", vw0), ("w1", vw1), ("w2", vw2), ("w3", vw3),
          ("w4", vw4), ("w5", vw5), ("w6", vw6), ("w7", vw7),
          ("ch", vch), ("i", vi)])
        (qualifyExprF F (wrapStore desc.digest.isPtr
          (.construct (dataName desc.digest.dataId) (some []) desc.digest.mkCtor
            [vE "u0", vE "u1", vE "u2", vE "u3", vE "u4", vE "u5", vE "u6", vE "u7"]))) h r h' :=
      b8
    refine evalExprN_wrapStore_inv (fun _ hEq => hEq) (fun v hm evC => ?_) b8'
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, vE,
      qualifyName_dataName] at evC
    obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
    cases hargs with | cons c0 t0 =>
    cases t0 with | cons c1 t1 =>
    cases t1 with | cons c2 t2 =>
    cases t2 with | cons c3 t3 =>
    cases t3 with | cons c4 t4 =>
    cases t4 with | cons c5 t5 =>
    cases t5 with | cons c6 t6 =>
    cases t6 with | cons c7 t7 =>
    cases t7
    obtain ⟨k0, rfl⟩ := evalExprN_var_inv c0; simp at k0; subst k0
    obtain ⟨k1, rfl⟩ := evalExprN_var_inv c1; simp at k1; subst k1
    obtain ⟨k2, rfl⟩ := evalExprN_var_inv c2; simp at k2; subst k2
    obtain ⟨k3, rfl⟩ := evalExprN_var_inv c3; simp at k3; subst k3
    obtain ⟨k4, rfl⟩ := evalExprN_var_inv c4; simp at k4; subst k4
    obtain ⟨k5, rfl⟩ := evalExprN_var_inv c5; simp at k5; subst k5
    obtain ⟨k6, rfl⟩ := evalExprN_var_inv c6; simp at k6; subst k6
    obtain ⟨k7, rfl⟩ := evalExprN_var_inv c7; simp at k7; subst k7
    exact ⟨Heap.Extends.refl _, rfl⟩
  exact ⟨hExtRel.1, dig, ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩, hExtRel.2⟩

/-- **Soundness of `Prog::_ixvm_read_digest_<D>` (depth-indexed)**: extends the heap
monotonically and yields a `< 2^32`-validated `DigestWords` satisfying `DigestWordsRel`. -/
theorem read_digest_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {d : Nat} {vch vi r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified (readDigestName desc)) [vch, vi] h r h') :
    Heap.Extends h h' ∧ ∃ dig : DigestWords, digestAllLt32 dig ∧ DigestWordsRel desc h' dig r :=
  read_digest_sound_N_core hix hrw.checkU32 hrw.readDigest ev

/-! ### `readKeyedBytes` Soundness (Induction on Derivation Depth) -/

/-- **Certified soundness of `Prog::_ixvm_read_keyed_bytes_<D>` (depth-indexed)**:
regardless of untrusted count/key/length/stream hint advice, every finite evaluation
extends the heap monotonically and yields a finite `List (DigestWords × List UInt8)`
whose every key is `< 2^32`, related by `KeyedBytesListRel`. -/
theorem read_keyed_bytes_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc) :
    ∀ (d : Nat) {vch vi vn r : SourceValue F} {h h' : Heap F},
      EvalFnN world d (qualified (readKeyedBytesName desc)) [vch, vi, vn] h r h' →
      Heap.Extends h h' ∧
      ∃ xs : List (DigestWords × List UInt8),
        (∀ x ∈ xs, digestAllLt32 x.1) ∧ KeyedBytesListRel desc h' xs r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro vch vi vn r h h' ev
    have hPlain : isPlainExpr (qualifyExprF F (readKeyedBytesBody desc)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readKeyedBytesBody desc
    obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readKeyedBytes hPlain ev
    simp only [List.zip_cons_cons, List.zip_nil_right] at body
    obtain ⟨vn', hm0, evScrut, hArm⟩ := evalExprN_match_lit_wild_inv body
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrut
    obtain ⟨hlN, hh0⟩ := evalExprN_var_inv evScrut
    subst hm0
    simp at hlN; subst hlN
    rcases hArm with ⟨_, evNil⟩ | ⟨_, evCons⟩
    · -- `n == 0` arm → `[]`
      have hNil : Heap.Extends h h' ∧
          BoxedValRel desc.bytesList.isPtr
            (fun _ (_ : Unit) w =>
              w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.nilCtor [])
            h' () r := by
        refine evalExprN_wrapStore_inv (fun _ hEq => hEq) (fun v hm evC => ?_) evNil
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs
        exact ⟨Heap.Extends.refl _, rfl⟩
      exact ⟨hNil.1, [], (fun _ hx => nomatch hx), hNil.2⟩
    · -- `n ≠ 0` arm → read `(k, bs)` and recurse at strictly smaller depth `dTl < d`
      simp only [letE, callE, vE, litE, addE, subE,
        qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map, qualifyName_readDigest, qualifyName_streamToDataByteList,
        qualifyName_readKeyedBytes] at evCons
      have hqRbs : qualifyName "IxVMIO::read_byte_stream" = "IxVMIO::read_byte_stream" := by decide
      rw [hqRbs] at evCons
      -- 1. `k := readDigest(ch, i)`
      obtain ⟨vk, h1, evK, b1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨_, _, _, _, _, _, eCh1, eI1, fcK⟩ := evalExprN_call2_inv evK
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI1
      obtain ⟨ext01, k, hkLt, hkRel⟩ := read_digest_sound_N hix hrw fcK
      -- 2. `(off, len) := hint "ixvm.params.span"`
      obtain ⟨vOff, vLen, h2, evSpan, b2⟩ := evalExprN_let_tuple2_inv b1
      have hh2 : h2 = h1 := evalExprN_hint_tuple2_var_heap evSpan
      subst h2
      -- 3. `s := IxVMIO::read_byte_stream(ch, off, len)`
      obtain ⟨vS, h3, evS, b3⟩ := evalExprN_let_bind_inv b2
      obtain ⟨_, _, _, _, _, _, _, _, eCh2, eOff, eLen, fcS⟩ := evalExprN_call3_inv evS
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eOff
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eLen
      obtain ⟨ext13, bs, hsRel, _⟩ := ixvmIo_read_byte_stream_sound hix fcS.toEvalFn
      -- 4. `bs := streamToDataByteList(s)`
      obtain ⟨vBs, h4, evBs, b4⟩ := evalExprN_let_bind_inv b3
      obtain ⟨_, _, _, _, eSV, fcBs⟩ := evalExprN_call1_inv evBs
      obtain ⟨hlS, rfl⟩ := evalExprN_var_inv eSV; simp at hlS; subst hlS
      obtain ⟨ext34, hbsRel⟩ := streamToDataByteList_sound hix
        (hasDoubleColon_dataName desc.bytes.dataId)
        (hasDoubleColon_streamToDataByteList desc)
        hrw.streamToBytes hsRel fcBs.toEvalFn
      -- 5. `pair := wrapStore ... (.construct ... [wrapStore ... k, wrapStore ... bs])`
      obtain ⟨vPair, h5, evPair, b5⟩ := evalExprN_let_bind_inv b4
      have hPair : Heap.Extends h4 h5 ∧ KeyedBytesPairRel desc h5 (k, bs) vPair := by
        have evPair' : EvalExprN world d []
            ([("bs", vBs), ("s", vS), ("off", vOff), ("len", vLen),
              ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.bytesPair.isPtr
              (.construct (dataName desc.bytesPair.dataId) (some []) desc.bytesPair.mkCtor
                [wrapStore desc.bytesPair.fstNeedsPtr (vE "k"),
                 wrapStore desc.bytesPair.sndNeedsPtr (vE "bs")]))) h4 vPair h5 :=
          evPair
        refine evalExprN_wrapStore_inv
          (fun ext' ⟨wk, wbs, hw, hk', hbs'⟩ =>
            ⟨wk, wbs, hw,
              BoxedValRel.mono ext' hk' (fun e h' => DigestWordsRel.mono e h'),
              BoxedValRel.mono ext' hbs' (fun e h' => DataByteListRel.mono e h')⟩)
          (fun v hm evC => ?_) evPair'
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs with | cons evFst t1 =>
        cases t1 with | cons evSnd t2 =>
        cases t2
        rename_i wk h4a wbs
        have hFst : Heap.Extends h4 h4a ∧
            BoxedValRel desc.bytesPair.fstNeedsPtr (DigestWordsRel desc) h4a k wk :=
          evalExprN_wrapStore_var_inv evFst
            (hkRel.mono (ext13.trans ext34)) (fun e h' => DigestWordsRel.mono e h') (by simp)
        have hSnd : Heap.Extends h4a hm ∧
            BoxedValRel desc.bytesPair.sndNeedsPtr
              (DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
              hm bs wbs :=
          evalExprN_wrapStore_var_inv evSnd
            (hbsRel.mono hFst.1) (fun e h' => DataByteListRel.mono e h') (by simp)
        exact ⟨hFst.1.trans hSnd.1, wk, wbs, rfl,
          BoxedValRel.mono hSnd.1 hFst.2 (fun e h' => DigestWordsRel.mono e h'), hSnd.2⟩
      -- 6. `tl := readKeyedBytes(ch, i + 1, n - 1)`
      obtain ⟨vTl, h6, evTl, b6⟩ := evalExprN_let_bind_inv b5
      obtain ⟨dTl, _, _, _, _, _, _, hlt, eCh3, eAdd, eSub, fcTl⟩ := evalExprN_call3_inv evTl
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh3
      obtain ⟨_, _, _, eI3, eLit1a, _⟩ := evalExprN_binary_inv eAdd
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1a
      obtain ⟨_, _, _, eN3, eLit1b, _⟩ := evalExprN_binary_inv eSub
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eN3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1b
      obtain ⟨ext56, xs, hXsLt, hXsRel⟩ := ih dTl hlt fcTl
      -- 7. `cons(pair, tl)`
      have hCons : Heap.Extends h6 h' ∧ KeyedBytesListRel desc h' ((k, bs) :: xs) r := by
        have b6' : EvalExprN world d []
            ([("tl", vTl), ("pair", vPair), ("bs", vBs), ("s", vS), ("off", vOff), ("len", vLen),
              ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.bytesList.isPtr
              (.construct (dataName desc.bytesList.dataId) (some []) desc.bytesList.consCtor
                [wrapStore desc.bytesList.headNeedsPtr (vE "pair"),
                 wrapStore desc.bytesList.tailNeedsPtr (vE "tl")]))) h6 r h' :=
          b6
        have hBox : Heap.Extends h6 h' ∧
            BoxedValRel desc.bytesList.isPtr
              (fun h'' (_ : Unit) w => ∃ whd wtl,
                w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whd, wtl] ∧
                BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairRel desc) h'' (k, bs) whd ∧
                BoxedValRel desc.bytesList.tailNeedsPtr (KeyedBytesListRel desc) h'' xs wtl)
              h' () r := by
          refine evalExprN_wrapStore_inv
            (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
              ⟨whd, wtl, hw,
                BoxedValRel.mono ext' hhd (fun e h' => KeyedBytesPairRel.mono e h'),
                BoxedValRel.mono ext' htl (fun e h' => KeyedBytesListRel.mono e h')⟩)
            (fun v hm evC => ?_) b6'
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
            qualifyName_dataName] at evC
          obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
          cases hargs with | cons evHd t1 =>
          cases t1 with | cons evTl' t2 =>
          cases t2
          rename_i whd h6a wtl
          have hHd : Heap.Extends h6 h6a ∧
              BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairRel desc) h6a (k, bs) whd :=
            evalExprN_wrapStore_var_inv evHd
              (hPair.2.mono ext56) (fun e h' => KeyedBytesPairRel.mono e h') (by simp)
          have hTl : Heap.Extends h6a hm ∧
              BoxedValRel desc.bytesList.tailNeedsPtr (KeyedBytesListRel desc) hm xs wtl :=
            evalExprN_wrapStore_var_inv evTl'
              (hXsRel.mono hHd.1) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
          exact ⟨hHd.1.trans hTl.1, whd, wtl, rfl,
            BoxedValRel.mono hTl.1 hHd.2 (fun e h' => KeyedBytesPairRel.mono e h'), hTl.2⟩
        exact ⟨hBox.1, hBox.2⟩
      refine ⟨ext01.trans (ext13.trans (ext34.trans (hPair.1.trans (ext56.trans hCons.1)))),
        (k, bs) :: xs, ?_, hCons.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hkLt
      · exact hXsLt x htl

/-- **Certified soundness of `Prog::_ixvm_read_keyed_bytes_<D>` (unbounded `EvalFn`)**. -/
theorem read_keyed_bytes_sound {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {vch vi vn r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified (readKeyedBytesName desc)) [vch, vi, vn] h r h') :
    Heap.Extends h h' ∧
    ∃ xs : List (DigestWords × List UInt8),
      (∀ x ∈ xs, digestAllLt32 x.1) ∧ KeyedBytesListRel desc h' xs r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact read_keyed_bytes_sound_N hix hrw d evN

/-! ### `readKeyedTags` Soundness (Induction on Derivation Depth) -/

private theorem read_keyed_tags_sound_N_core {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc}
    (hU32 : WorldHasFn world (qualified checkU32Name) ["x"] (qualifyExprF F checkU32Body))
    (hDig : WorldHasFn world (qualified (readDigestName desc)) ["ch", "i"]
      (qualifyExprF F (readDigestBody desc)))
    (hTags : WorldHasFn world (qualified (readKeyedTagsName desc)) ["ch", "i", "n"]
      (qualifyExprF F (readKeyedTagsBody desc))) :
    ∀ (d : Nat) {vch vi vn r : SourceValue F} {h h' : Heap F},
      EvalFnN world d (qualified (readKeyedTagsName desc)) [vch, vi, vn] h r h' →
      Heap.Extends h h' ∧
      ∃ xs : List (DigestWords × Nat),
        (∀ x ∈ xs, digestAllLt32 x.1) ∧
        (∀ x ∈ xs, x.2 < natLimit) ∧
        KeyedTagsListRel desc h' xs r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro vch vi vn r h h' ev
    have hPlain : isPlainExpr (qualifyExprF F (readKeyedTagsBody desc)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readKeyedTagsBody desc
    obtain ⟨_, body⟩ := evalFnN_plain_inv hTags hPlain ev
    simp only [List.zip_cons_cons, List.zip_nil_right] at body
    obtain ⟨vn', hm0, evScrut, hArm⟩ := evalExprN_match_lit_wild_inv body
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrut
    obtain ⟨hlN, hh0⟩ := evalExprN_var_inv evScrut
    subst hm0
    simp at hlN; subst hlN
    rcases hArm with ⟨_, evNil⟩ | ⟨_, evCons⟩
    · -- `n == 0` arm → `[]`
      have hNil : Heap.Extends h h' ∧
          BoxedValRel desc.tagsList.isPtr
            (fun _ (_ : Unit) w =>
              w = .construct (dataQName desc.tagsList.dataId) desc.tagsList.nilCtor [])
            h' () r := by
        refine evalExprN_wrapStore_inv (fun _ hEq => hEq) (fun v hm evC => ?_) evNil
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs
        exact ⟨Heap.Extends.refl _, rfl⟩
      exact ⟨hNil.1, [], (fun _ hx => nomatch hx), (fun _ hx => nomatch hx), hNil.2⟩
    · -- `n ≠ 0` arm → read `(k, tag)` and recurse at strictly smaller depth `dTl < d`
      simp only [letE, callE, vE, litE, addE, subE,
        qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map, qualifyName_readDigest, qualifyName_readKeyedTags] at evCons
      have hqTag : qualifyName "IxVMIO::read_tag" = "IxVMIO::read_tag" := by decide
      rw [hqTag] at evCons
      -- 1. `k := readDigest(ch, i)`
      obtain ⟨vk, h1, evK, b1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨_, _, _, _, _, _, eCh1, eI1, fcK⟩ := evalExprN_call2_inv evK
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI1
      obtain ⟨ext01, k, hkLt, hkRel⟩ := read_digest_sound_N_core hix hU32 hDig fcK
      -- 2. `keyArr := hint`
      obtain ⟨vKeyArr, h2, evKeyArr, b2⟩ := evalExprN_let_bind_inv b1
      have hh2 : h2 = h1 := evalExprN_hint_tuple2_var_heap evKeyArr
      subst h2
      -- 3. `tag := IxVMIO::read_tag(ch, keyArr)`
      obtain ⟨vTag, h3, evTag, b3⟩ := evalExprN_let_bind_inv b2
      obtain ⟨_, _, _, hmA, hmB, _, eCh2, eKey, fcTag⟩ := evalExprN_call2_inv evTag
      obtain ⟨_, hhA⟩ := evalExprN_var_inv eCh2; subst hmA
      obtain ⟨_, hhB⟩ := evalExprN_var_inv eKey; subst hmB
      obtain ⟨hh3, tagVal, hTagLt, rfl⟩ := ixvmIo_read_tag_sound hix fcTag.toEvalFn; subst h3
      -- 4. `pair := wrapStore ... (.construct ... [wrapStore ... k, wrapStore ... tag])`
      obtain ⟨vPair, h4, evPair, b4⟩ := evalExprN_let_bind_inv b3
      have hPair : Heap.Extends h1 h4 ∧ KeyedTagsPairRel desc h4 (k, tagVal) vPair := by
        have evPair' : EvalExprN world d []
            ([("tag", .field (tagVal : F)), ("keyArr", vKeyArr), ("k", vk),
              ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.tagsPair.isPtr
              (.construct (dataName desc.tagsPair.dataId) (some []) desc.tagsPair.mkCtor
                [wrapStore desc.tagsPair.fstNeedsPtr (vE "k"),
                 wrapStore desc.tagsPair.sndNeedsPtr (vE "tag")]))) h1 vPair h4 :=
          evPair
        refine evalExprN_wrapStore_inv
          (fun ext' ⟨wk, wtag, hw, hk', ht'⟩ =>
            ⟨wk, wtag, hw,
              BoxedValRel.mono ext' hk' (fun e h' => DigestWordsRel.mono e h'),
              BoxedValRel.mono ext' ht' (fun _ hEq => hEq)⟩)
          (fun v hm evC => ?_) evPair'
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs with | cons evFst t1 =>
        cases t1 with | cons evSnd t2 =>
        cases t2
        rename_i wk h1a wtag
        have hFst : Heap.Extends h1 h1a ∧
            BoxedValRel desc.tagsPair.fstNeedsPtr (DigestWordsRel desc) h1a k wk :=
          evalExprN_wrapStore_var_inv evFst hkRel (fun e h' => DigestWordsRel.mono e h') (by simp)
        have hSnd : Heap.Extends h1a hm ∧
            BoxedValRel desc.tagsPair.sndNeedsPtr (fun _ n w' => w' = .field (n : F)) hm tagVal wtag :=
          evalExprN_wrapStore_var_inv evSnd rfl (fun _ hEq => hEq) (by simp)
        exact ⟨hFst.1.trans hSnd.1, wk, wtag, rfl,
          BoxedValRel.mono hSnd.1 hFst.2 (fun e h' => DigestWordsRel.mono e h'), hSnd.2⟩
      -- 5. `tl := readKeyedTags(ch, i + 1, n - 1)`
      obtain ⟨vTl, h5, evTl, b5⟩ := evalExprN_let_bind_inv b4
      obtain ⟨dTl, _, _, _, _, _, _, hlt, eCh3, eAdd, eSub, fcTl⟩ := evalExprN_call3_inv evTl
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh3
      obtain ⟨_, _, _, eI3, eLit1a, _⟩ := evalExprN_binary_inv eAdd
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1a
      obtain ⟨_, _, _, eN3, eLit1b, _⟩ := evalExprN_binary_inv eSub
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eN3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1b
      obtain ⟨ext45, xs, hXsLt, hXsTag, hXsRel⟩ := ih dTl hlt fcTl
      -- 6. `cons(pair, tl)`
      have hCons : Heap.Extends h5 h' ∧ KeyedTagsListRel desc h' ((k, tagVal) :: xs) r := by
        have b5' : EvalExprN world d []
            ([("tl", vTl), ("pair", vPair), ("tag", .field (tagVal : F)), ("keyArr", vKeyArr),
              ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.tagsList.isPtr
              (.construct (dataName desc.tagsList.dataId) (some []) desc.tagsList.consCtor
                [wrapStore desc.tagsList.headNeedsPtr (vE "pair"),
                 wrapStore desc.tagsList.tailNeedsPtr (vE "tl")]))) h5 r h' :=
          b5
        have hBox : Heap.Extends h5 h' ∧
            BoxedValRel desc.tagsList.isPtr
              (fun h'' (_ : Unit) w => ∃ whd wtl,
                w = .construct (dataQName desc.tagsList.dataId) desc.tagsList.consCtor [whd, wtl] ∧
                BoxedValRel desc.tagsList.headNeedsPtr (KeyedTagsPairRel desc) h'' (k, tagVal) whd ∧
                BoxedValRel desc.tagsList.tailNeedsPtr (KeyedTagsListRel desc) h'' xs wtl)
              h' () r := by
          refine evalExprN_wrapStore_inv
            (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
              ⟨whd, wtl, hw,
                BoxedValRel.mono ext' hhd (fun e h' => KeyedTagsPairRel.mono e h'),
                BoxedValRel.mono ext' htl (fun e h' => KeyedTagsListRel.mono e h')⟩)
            (fun v hm evC => ?_) b5'
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
            qualifyName_dataName] at evC
          obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
          cases hargs with | cons evHd t1 =>
          cases t1 with | cons evTl' t2 =>
          cases t2
          rename_i whd h5a wtl
          have hHd : Heap.Extends h5 h5a ∧
              BoxedValRel desc.tagsList.headNeedsPtr (KeyedTagsPairRel desc) h5a (k, tagVal) whd :=
            evalExprN_wrapStore_var_inv evHd
              (hPair.2.mono ext45) (fun e h' => KeyedTagsPairRel.mono e h') (by simp)
          have hTl : Heap.Extends h5a hm ∧
              BoxedValRel desc.tagsList.tailNeedsPtr (KeyedTagsListRel desc) hm xs wtl :=
            evalExprN_wrapStore_var_inv evTl'
              (hXsRel.mono hHd.1) (fun e h' => KeyedTagsListRel.mono e h') (by simp)
          exact ⟨hHd.1.trans hTl.1, whd, wtl, rfl,
            BoxedValRel.mono hTl.1 hHd.2 (fun e h' => KeyedTagsPairRel.mono e h'), hTl.2⟩
        exact ⟨hBox.1, hBox.2⟩
      refine ⟨ext01.trans (hPair.1.trans (ext45.trans hCons.1)), (k, tagVal) :: xs, ?_, ?_, hCons.2⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hkLt
        · exact hXsLt x htl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hTagLt
        · exact hXsTag x htl

/-- **Certified soundness of `Prog::_ixvm_read_keyed_tags_<D>` (depth-indexed)**:
regardless of untrusted count/key/tag hint advice, every finite evaluation extends
the heap monotonically and yields a finite `List (DigestWords × Nat)` whose every
key is `< 2^32` and every tag is `< 2^56`, related by `KeyedTagsListRel`. -/
theorem read_keyed_tags_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc) :
    ∀ (d : Nat) {vch vi vn r : SourceValue F} {h h' : Heap F},
      EvalFnN world d (qualified (readKeyedTagsName desc)) [vch, vi, vn] h r h' →
      Heap.Extends h h' ∧
      ∃ xs : List (DigestWords × Nat),
        (∀ x ∈ xs, digestAllLt32 x.1) ∧
        (∀ x ∈ xs, x.2 < natLimit) ∧
        KeyedTagsListRel desc h' xs r :=
  read_keyed_tags_sound_N_core hix hrw.checkU32 hrw.readDigest hrw.readKeyedTags

/-- **Certified soundness of `Prog::_ixvm_read_keyed_tags_<D>` (unbounded `EvalFn`)**. -/
theorem read_keyed_tags_sound {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {vch vi vn r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified (readKeyedTagsName desc)) [vch, vi, vn] h r h') :
    Heap.Extends h h' ∧
    ∃ xs : List (DigestWords × Nat),
      (∀ x ∈ xs, digestAllLt32 x.1) ∧
      (∀ x ∈ xs, x.2 < natLimit) ∧
      KeyedTagsListRel desc h' xs r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact read_keyed_tags_sound_N hix hrw d evN

/-! ### `readParams` Soundness -/

/-- **Certified soundness of `Prog::_ixvm_read_params_<D>` (depth-indexed)**:
any finite evaluation extends the heap monotonically and yields a finite `VerifyParams`
with `< 2^32` keys and `< 2^56` hint tags, related to `r` via `ParamsRel`. -/
theorem read_params_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {d : Nat} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified (readParamsName desc)) [] h r h') :
    Heap.Extends h h' ∧
    ∃ p : VerifyParams, p.allKeysLt32 ∧ p.allHintsLt56 ∧ ParamsRel desc h' p r := by
  have hPlain : isPlainExpr (qualifyExprF F (readParamsBody desc)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readParamsBody desc
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readParams hPlain ev
  simp only [readParamsBody, letE, callE, vE, litE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_nil_right, qualifyName_streamToDataByteList, qualifyName_readKeyedBytes,
    qualifyName_readKeyedTags] at body
  have hqRbs : qualifyName "IxVMIO::read_byte_stream" = "IxVMIO::read_byte_stream" := by decide
  rw [hqRbs] at body
  -- Channel 0: claim
  obtain ⟨vCLen, h1, evCLen, b1⟩ := evalExprN_let_bind_inv body
  have hh1 : h1 = h := evalExprN_hint_lit_heap evCLen; subst h1
  obtain ⟨vCS, h2, evCS, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, _, _, hm0a, hm0b, hm0c, _, eC0, eC1, eCL, fcCS⟩ := evalExprN_call3_inv evCS
  obtain ⟨_, hh0a⟩ := evalExprN_literal_inv eC0; subst hm0a
  obtain ⟨_, hh0b⟩ := evalExprN_literal_inv eC1; subst hm0b
  obtain ⟨_, hh0c⟩ := evalExprN_var_inv eCL; subst hm0c
  obtain ⟨ext02, claimBs, hCSRel, _⟩ := ixvmIo_read_byte_stream_sound hix fcCS.toEvalFn
  obtain ⟨vClaim, h3, evClaim, b3⟩ := evalExprN_let_bind_inv b2
  obtain ⟨_, _, hmCS, _, eCSV, fcClaim⟩ := evalExprN_call1_inv evClaim
  obtain ⟨hlCS, hhCS⟩ := evalExprN_var_inv eCSV; subst hmCS; simp at hlCS; subst hlCS
  obtain ⟨ext23, hClaimRel⟩ := streamToDataByteList_sound hix
    (hasDoubleColon_dataName desc.bytes.dataId)
    (hasDoubleColon_streamToDataByteList desc)
    hrw.streamToBytes hCSRel fcClaim.toEvalFn
  -- Channel 2: consts
  obtain ⟨vN1, h4a, evN1, b4a⟩ := evalExprN_let_bind_inv b3
  have hh4a : h4a = h3 := evalExprN_hint_lit_heap evN1; subst h4a
  obtain ⟨vConsts, h4, evConsts, b4⟩ := evalExprN_let_bind_inv b4a
  obtain ⟨_, _, _, _, hm1a, hm1b, hm1c, _, e1a, e1b, e1c, fcConsts⟩ := evalExprN_call3_inv evConsts
  obtain ⟨_, hh1a⟩ := evalExprN_literal_inv e1a; subst hm1a
  obtain ⟨_, hh1b⟩ := evalExprN_literal_inv e1b; subst hm1b
  obtain ⟨_, hh1c⟩ := evalExprN_var_inv e1c; subst hm1c
  obtain ⟨ext34, constsXs, hConstsLt, hConstsRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcConsts
  -- Channel 4: blobs
  obtain ⟨vN2, h5a, evN2, b5a⟩ := evalExprN_let_bind_inv b4
  have hh5a : h5a = h4 := evalExprN_hint_lit_heap evN2; subst h5a
  obtain ⟨vBlobs, h5, evBlobs, b5⟩ := evalExprN_let_bind_inv b5a
  obtain ⟨_, _, _, _, hm2a, hm2b, hm2c, _, e2a, e2b, e2c, fcBlobs⟩ := evalExprN_call3_inv evBlobs
  obtain ⟨_, hh2a⟩ := evalExprN_literal_inv e2a; subst hm2a
  obtain ⟨_, hh2b⟩ := evalExprN_literal_inv e2b; subst hm2b
  obtain ⟨_, hh2c⟩ := evalExprN_var_inv e2c; subst hm2c
  obtain ⟨ext45, blobsXs, hBlobsLt, hBlobsRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcBlobs
  -- Channel 6: roles
  obtain ⟨vN3, h6a, evN3, b6a⟩ := evalExprN_let_bind_inv b5
  have hh6a : h6a = h5 := evalExprN_hint_lit_heap evN3; subst h6a
  obtain ⟨vRoles, h6, evRoles, b6⟩ := evalExprN_let_bind_inv b6a
  obtain ⟨_, _, _, _, hm3a, hm3b, hm3c, _, e3a, e3b, e3c, fcRoles⟩ := evalExprN_call3_inv evRoles
  obtain ⟨_, hh3a⟩ := evalExprN_literal_inv e3a; subst hm3a
  obtain ⟨_, hh3b⟩ := evalExprN_literal_inv e3b; subst hm3b
  obtain ⟨_, hh3c⟩ := evalExprN_var_inv e3c; subst hm3c
  obtain ⟨ext56, rolesXs, hRolesLt, hRolesRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcRoles
  -- Channel 1: trees
  obtain ⟨vN4, h7a, evN4, b7a⟩ := evalExprN_let_bind_inv b6
  have hh7a : h7a = h6 := evalExprN_hint_lit_heap evN4; subst h7a
  obtain ⟨vTrees, h7, evTrees, b7⟩ := evalExprN_let_bind_inv b7a
  obtain ⟨_, _, _, _, hm4a, hm4b, hm4c, _, e4a, e4b, e4c, fcTrees⟩ := evalExprN_call3_inv evTrees
  obtain ⟨_, hh4aa⟩ := evalExprN_literal_inv e4a; subst hm4a
  obtain ⟨_, hh4bb⟩ := evalExprN_literal_inv e4b; subst hm4b
  obtain ⟨_, hh4cc⟩ := evalExprN_var_inv e4c; subst hm4c
  obtain ⟨ext67, treesXs, hTreesLt, hTreesRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcTrees
  -- Channel 3: hints
  obtain ⟨vN5, h8a, evN5, b8a⟩ := evalExprN_let_bind_inv b7
  have hh8a : h8a = h7 := evalExprN_hint_lit_heap evN5; subst h8a
  obtain ⟨vHints, h8, evHints, b8⟩ := evalExprN_let_bind_inv b8a
  obtain ⟨_, _, _, _, hm5a, hm5b, hm5c, _, e5a, e5b, e5c, fcHints⟩ := evalExprN_call3_inv evHints
  obtain ⟨_, hh5aa⟩ := evalExprN_literal_inv e5a; subst hm5a
  obtain ⟨_, hh5bb⟩ := evalExprN_literal_inv e5b; subst hm5b
  obtain ⟨_, hh5cc⟩ := evalExprN_var_inv e5c; subst hm5c
  obtain ⟨ext78, hintsXs, hHintsLt, hHintsTag, hHintsRel⟩ := read_keyed_tags_sound_N hix hrw _ fcHints
  -- Channel 7: advice
  obtain ⟨vN6, h9a, evN6, b9a⟩ := evalExprN_let_bind_inv b8
  have hh9a : h9a = h8 := evalExprN_hint_lit_heap evN6; subst h9a
  obtain ⟨vAdvice, h9, evAdvice, b9⟩ := evalExprN_let_bind_inv b9a
  obtain ⟨_, _, _, _, hm6a, hm6b, hm6c, _, e6a, e6b, e6c, fcAdvice⟩ := evalExprN_call3_inv evAdvice
  obtain ⟨_, hh6aa⟩ := evalExprN_literal_inv e6a; subst hm6a
  obtain ⟨_, hh6bb⟩ := evalExprN_literal_inv e6b; subst hm6b
  obtain ⟨_, hh6cc⟩ := evalExprN_var_inv e6c; subst hm6c
  obtain ⟨ext89, adviceXs, hAdviceLt, hAdviceRel⟩ := read_keyed_bytes_sound_N hix hrw _ fcAdvice
  -- Assemble `VerifyParams`
  let p : VerifyParams :=
    { claim := claimBs, consts := constsXs, blobs := blobsXs, roles := rolesXs,
      trees := treesXs, hints := hintsXs, advice := adviceXs }
  have ext39 : Heap.Extends h3 h9 := ext34.trans (ext45.trans (ext56.trans (ext67.trans (ext78.trans ext89))))
  have ext49 : Heap.Extends h4 h9 := ext45.trans (ext56.trans (ext67.trans (ext78.trans ext89)))
  have ext59 : Heap.Extends h5 h9 := ext56.trans (ext67.trans (ext78.trans ext89))
  have ext69 : Heap.Extends h6 h9 := ext67.trans (ext78.trans ext89)
  have ext79 : Heap.Extends h7 h9 := ext78.trans ext89
  have hP : Heap.Extends h9 h' ∧ ParamsRel desc h' p r := by
    have b9' : EvalExprN world d []
        ([("fAdvice", vAdvice), ("nAdvice", vN6), ("fHints", vHints), ("nHints", vN5),
          ("fTrees", vTrees), ("nTrees", vN4), ("fRoles", vRoles), ("nRoles", vN3),
          ("fBlobs", vBlobs), ("nBlobs", vN2), ("fConsts", vConsts), ("nConsts", vN1),
          ("fClaim", vClaim), ("claimS", vCS), ("claimLen", vCLen)])
        (qualifyExprF F (wrapStore desc.params.isPtr
          (.construct (dataName desc.params.dataId) (some []) desc.params.mkCtor
            [wrapStore desc.params.claimNeedsPtr (vE "fClaim"),
             wrapStore desc.params.constsNeedsPtr (vE "fConsts"),
             wrapStore desc.params.blobsNeedsPtr (vE "fBlobs"),
             wrapStore desc.params.rolesNeedsPtr (vE "fRoles"),
             wrapStore desc.params.treesNeedsPtr (vE "fTrees"),
             wrapStore desc.params.hintsNeedsPtr (vE "fHints"),
             wrapStore desc.params.adviceNeedsPtr (vE "fAdvice")]))) h9 r h' :=
      b9
    refine evalExprN_wrapStore_inv
      (fun ext' ⟨w0, w1, w2, w3, w4, w5, w6, hw, r0, r1, r2, r3, r4, r5, r6⟩ =>
        ⟨w0, w1, w2, w3, w4, w5, w6, hw,
          BoxedValRel.mono ext' r0 (fun e h' => DataByteListRel.mono e h'),
          BoxedValRel.mono ext' r1 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext' r2 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext' r3 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext' r4 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext' r5 (fun e h' => KeyedTagsListRel.mono e h'),
          BoxedValRel.mono ext' r6 (fun e h' => KeyedBytesListRel.mono e h')⟩)
      (fun v hm evC => ?_) b9'
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      qualifyName_dataName] at evC
    obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
    cases hargs with | cons e0 t0 =>
    cases t0 with | cons e1 t1 =>
    cases t1 with | cons e2 t2 =>
    cases t2 with | cons e3 t3 =>
    cases t3 with | cons e4 t4 =>
    cases t4 with | cons e5 t5 =>
    cases t5 with | cons e6 t6 =>
    cases t6
    rename_i w0 ha0 w1 ha1 w2 ha2 w3 ha3 w4 ha4 w5 ha5 w6
    have r0 := evalExprN_wrapStore_var_inv e0
      (hClaimRel.mono ext39) (fun e h' => DataByteListRel.mono e h') (by simp)
    have r1 := evalExprN_wrapStore_var_inv e1
      (hConstsRel.mono (ext49.trans r0.1)) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have r2 := evalExprN_wrapStore_var_inv e2
      (hBlobsRel.mono (ext59.trans (r0.1.trans r1.1))) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have r3 := evalExprN_wrapStore_var_inv e3
      (hRolesRel.mono (ext69.trans (r0.1.trans (r1.1.trans r2.1)))) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have r4 := evalExprN_wrapStore_var_inv e4
      (hTreesRel.mono (ext79.trans (r0.1.trans (r1.1.trans (r2.1.trans r3.1))))) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have r5 := evalExprN_wrapStore_var_inv e5
      (hHintsRel.mono (ext89.trans (r0.1.trans (r1.1.trans (r2.1.trans (r3.1.trans r4.1)))))) (fun e h' => KeyedTagsListRel.mono e h') (by simp)
    have r6 := evalExprN_wrapStore_var_inv e6
      (hAdviceRel.mono (r0.1.trans (r1.1.trans (r2.1.trans (r3.1.trans (r4.1.trans r5.1)))))) (fun e h' => KeyedBytesListRel.mono e h') (by simp)
    have ex56 := r6.1
    have ex46 := r5.1.trans ex56
    have ex36 := r4.1.trans ex46
    have ex26 := r3.1.trans ex36
    have ex16 := r2.1.trans ex26
    have ex06 := r1.1.trans ex16
    exact ⟨r0.1.trans ex06, w0, w1, w2, w3, w4, w5, w6, rfl,
      BoxedValRel.mono ex06 r0.2 (fun e h' => DataByteListRel.mono e h'),
      BoxedValRel.mono ex16 r1.2 (fun e h' => KeyedBytesListRel.mono e h'),
      BoxedValRel.mono ex26 r2.2 (fun e h' => KeyedBytesListRel.mono e h'),
      BoxedValRel.mono ex36 r3.2 (fun e h' => KeyedBytesListRel.mono e h'),
      BoxedValRel.mono ex46 r4.2 (fun e h' => KeyedBytesListRel.mono e h'),
      BoxedValRel.mono ex56 r5.2 (fun e h' => KeyedTagsListRel.mono e h'),
      r6.2⟩
  exact ⟨ext02.trans (ext23.trans (ext39.trans hP.1)), p,
    ⟨hConstsLt, hBlobsLt, hRolesLt, hTreesLt, hHintsLt, hAdviceLt⟩, hHintsTag, hP.2⟩

/-- **Certified soundness of `Prog::_ixvm_read_params_<D>` (unbounded `EvalFn`)**. -/
theorem read_params_sound {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified (readParamsName desc)) [] h r h') :
    Heap.Extends h h' ∧
    ∃ p : VerifyParams, p.allKeysLt32 ∧ p.allHintsLt56 ∧ ParamsRel desc h' p r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact read_params_sound_N hix hrw evN

/-! ### Section 7: Entry Wrapper Inversion & Headline `paramsEntry_backward` Theorems -/

/-- **Entry inversion lemma (`paramsEntry_eval_root_N`)**: any accepted evaluation of
`entryName` on `ds.map .field` reads a valid `VerifyParams`, validates `ds = d.toFields`
with `digestAllLt32 d`, and evaluates `Prog::f<root>` at strictly smaller call depth
`dRoot < depth` to `.field 1`. -/
theorem paramsEntry_eval_root_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {root : FunId} {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    {depth : Nat} {ds : List F} {h' : Heap F}
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : DigestWords) (vp : SourceValue F) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsRel desc h1 p vp ∧
      EvalFnN world dRoot (qualified (funName root))
        (vp :: (digestToFields (F := F) d).map .field) h1 (.field 1) h' := by
  have hPlain : isPlainExpr (qualifyExprF F (paramsEntryBody desc (funName root))) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_paramsEntryBody desc (funName root)
  obtain ⟨hLen, body⟩ := evalFnN_plain_inv hentry hPlain ev
  simp only [paramsEntryParamNames, List.length_map, List.length_cons, List.length_nil] at hLen
  rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp only [paramsEntryBody, paramsEntryParamNames, letE, seqE, callE, vE, litE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_readParams,
      qualifyName_checkU32, qualifyName_funName, Nat.cast_one] at body
    -- 1. `p := readParams()`
    obtain ⟨vp, h1, evP, b0⟩ := evalExprN_let_bind_inv body
    obtain ⟨_, _, fcP⟩ := evalExprN_call0_inv evP
    obtain ⟨_, p, hKeys, hHints, hPRel⟩ := read_params_sound_N hix hrw fcP
    -- 2. `u0..u7 := checkU32(d0..d7)`
    obtain ⟨vu0, _, ev0, b1⟩ := evalExprN_let_bind_inv b0
    obtain ⟨_, vArg0, _, _, e0, fc0⟩ := evalExprN_call1_inv ev0
    obtain ⟨hl0, rfl⟩ := evalExprN_var_inv e0; simp at hl0; subst vArg0
    obtain ⟨rfl, n0, hn0, hx0, rfl⟩ := checkU32_sound_N hix hrw fc0
    injection hx0 with hx0; subst hx0
    obtain ⟨vu1, _, ev1, b2⟩ := evalExprN_let_bind_inv b1
    obtain ⟨_, vArg1, _, _, e1, fc1⟩ := evalExprN_call1_inv ev1
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1; simp at hl1; subst vArg1
    obtain ⟨rfl, n1, hn1, hx1, rfl⟩ := checkU32_sound_N hix hrw fc1
    injection hx1 with hx1; subst hx1
    obtain ⟨vu2, _, ev2, b3⟩ := evalExprN_let_bind_inv b2
    obtain ⟨_, vArg2, _, _, e2, fc2⟩ := evalExprN_call1_inv ev2
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2; simp at hl2; subst vArg2
    obtain ⟨rfl, n2, hn2, hx2, rfl⟩ := checkU32_sound_N hix hrw fc2
    injection hx2 with hx2; subst hx2
    obtain ⟨vu3, _, ev3, b4⟩ := evalExprN_let_bind_inv b3
    obtain ⟨_, vArg3, _, _, e3, fc3⟩ := evalExprN_call1_inv ev3
    obtain ⟨hl3, rfl⟩ := evalExprN_var_inv e3; simp at hl3; subst vArg3
    obtain ⟨rfl, n3, hn3, hx3, rfl⟩ := checkU32_sound_N hix hrw fc3
    injection hx3 with hx3; subst hx3
    obtain ⟨vu4, _, ev4, b5⟩ := evalExprN_let_bind_inv b4
    obtain ⟨_, vArg4, _, _, e4, fc4⟩ := evalExprN_call1_inv ev4
    obtain ⟨hl4, rfl⟩ := evalExprN_var_inv e4; simp at hl4; subst vArg4
    obtain ⟨rfl, n4, hn4, hx4, rfl⟩ := checkU32_sound_N hix hrw fc4
    injection hx4 with hx4; subst hx4
    obtain ⟨vu5, _, ev5, b6⟩ := evalExprN_let_bind_inv b5
    obtain ⟨_, vArg5, _, _, e5, fc5⟩ := evalExprN_call1_inv ev5
    obtain ⟨hl5, rfl⟩ := evalExprN_var_inv e5; simp at hl5; subst vArg5
    obtain ⟨rfl, n5, hn5, hx5, rfl⟩ := checkU32_sound_N hix hrw fc5
    injection hx5 with hx5; subst hx5
    obtain ⟨vu6, _, ev6, b7⟩ := evalExprN_let_bind_inv b6
    obtain ⟨_, vArg6, _, _, e6, fc6⟩ := evalExprN_call1_inv ev6
    obtain ⟨hl6, rfl⟩ := evalExprN_var_inv e6; simp at hl6; subst vArg6
    obtain ⟨rfl, n6, hn6, hx6, rfl⟩ := checkU32_sound_N hix hrw fc6
    injection hx6 with hx6; subst hx6
    obtain ⟨vu7, _, ev7, b8⟩ := evalExprN_let_bind_inv b7
    obtain ⟨_, vArg7, _, _, e7, fc7⟩ := evalExprN_call1_inv ev7
    obtain ⟨hl7, rfl⟩ := evalExprN_var_inv e7; simp at hl7; subst vArg7
    obtain ⟨rfl, n7, hn7, hx7, rfl⟩ := checkU32_sound_N hix hrw fc7
    injection hx7 with hx7; subst hx7
    -- 3. `r := f<root>(p, u0..u7)`
    obtain ⟨vr, h2, evRoot, b9⟩ := evalExprN_let_bind_inv b8
    obtain ⟨dRoot, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
      erP, er0, er1, er2, er3, er4, er5, er6, er7, fcRoot⟩ := evalExprN_call9_inv evRoot
    obtain ⟨kP, rfl⟩ := evalExprN_var_inv erP; simp at kP; subst kP
    obtain ⟨k0, rfl⟩ := evalExprN_var_inv er0; simp at k0; subst k0
    obtain ⟨k1, rfl⟩ := evalExprN_var_inv er1; simp at k1; subst k1
    obtain ⟨k2, rfl⟩ := evalExprN_var_inv er2; simp at k2; subst k2
    obtain ⟨k3, rfl⟩ := evalExprN_var_inv er3; simp at k3; subst k3
    obtain ⟨k4, rfl⟩ := evalExprN_var_inv er4; simp at k4; subst k4
    obtain ⟨k5, rfl⟩ := evalExprN_var_inv er5; simp at k5; subst k5
    obtain ⟨k6, rfl⟩ := evalExprN_var_inv er6; simp at k6; subst k6
    obtain ⟨k7, rfl⟩ := evalExprN_var_inv er7; simp at k7; subst k7
    -- 4. `assertEq(r, 1); ()`
    obtain ⟨_, h3, evAssert, evUnit⟩ := evalExprN_let_wildcard_inv b9
    obtain ⟨_, _, eR, eLit1, _⟩ := evalExprN_assertEq_inv evAssert
    obtain ⟨hlR, rfl⟩ := evalExprN_var_inv eR; simp at hlR; subst hlR
    obtain ⟨hVrEq, rfl⟩ := evalExprN_literal_inv eLit1
    subst hVrEq
    obtain ⟨_, rfl⟩ := evalExprN_tuple0_inv evUnit
    let dig : DigestWords := { w0 := n0, w1 := n1, w2 := n2, w3 := n3,
                               w4 := n4, w5 := n5, w6 := n6, w7 := n7 }
    exact ⟨p, dig, vp, _, dRoot, hlt, rfl, ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩,
      hKeys, hHints, hPRel, fcRoot⟩
  · simp at hLen

omit [DecidableEq F] in
private theorem tvr_fieldNat_eq_one {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} (fc : FieldCompatible64 F) {retR : Rep} {v : Fir.Val}
    (hfn : retR.isFieldNat = true)
    (htvr : TVR P cert feat h retR v (.field (1 : F))) :
    v = .lit (.nat 1) := by
  obtain ⟨n, _, hnLt, rfl, hEqF⟩ := htvr.fieldNat_inv hfn
  injection hEqF with hF
  have h1Lt : 1 < natLimit := by decide
  have h1Cast : (1 : F) = ((1 : Nat) : F) := by simp
  have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
  subst hn1
  rfl

/-- **Clock-Bounded Structured-Parameter Entry Backward Soundness (General `PtrEqClockBudget`)**:
every accepted `EvalFnN` derivation of `entryName` at call depth `depth` with `PtrEqClockBudget B`
yields a finite `p : VerifyParams`, a `< 2^32` digest `d` matching `ds`, and a terminating
`Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1))`
with `k ≤ depth + B` (hence `k ≤ depth + 1 + B`). -/
theorem paramsEntry_backward_bounded
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (desc : ParamsDesc) (hdesc : desc.matches P cert root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth B : Nat} {ds : List F} {h' : Heap F}
    (hbud : PtrEqClockBudget P cert sched h' (some B))
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : DigestWords) (k : Nat),
      k ≤ depth + B ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  obtain ⟨htvrs, hvsOk, hRetFn⟩ :=
    paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
  obtain ⟨k, v, hk, hrun, htvr⟩ :=
    typed_backward_sound_bounded fc lw hcore hfun hsz hbud htvrs hvsOk evRoot
  have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one fc hRetFn htvr
  subst hv1
  exact ⟨p, d, k, by omega, hds, hdLt, hKeys, hHints, hrun⟩

/-- **Unconditional Clock-Bounded Structured-Parameter Entry Backward Soundness (`ptrEq`-Free)**:
when `(discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = []`, yields `k ≤ depth`
(hence `k ≤ depth + 1`) with no `PtrEqClockBudget` hypothesis. -/
theorem paramsEntry_backward_bounded_noPtrEq
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hix : IxVMIOWorld world)
    (hwraps : (PtrEqReflect.discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = [])
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (desc : ParamsDesc) (hdesc : desc.matches P cert root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth : Nat} {ds : List F} {h' : Heap F}
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : DigestWords) (k : Nat),
      k ≤ depth ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun⟩ :=
    paramsEntry_backward_bounded fc lw hcore hix hfun hsz desc hdesc hentry hreaders
      (ptrEqClockBudget_of_wraps_nil h' hwraps) ev
  exact ⟨p, d, k, by omega, hds, hdLt, hKeys, hHints, hrun⟩

/-- **Unbounded Structured-Parameter Entry Backward Soundness (`paramsEntry_backward`)**:
every accepted `EvalFn` derivation of `entryName` on `ds.map .field` yields finite
prover parameters `p : VerifyParams`, a `< 2^32` digest `d` with `ds = d.toFields`,
and a terminating `Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1))`. -/
theorem paramsEntry_backward
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true) (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd) (hsz : root < P.size)
    (desc : ParamsDesc) (hdesc : desc.matches P cert root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {ds : List F} {h' : Heap F}
    (ev : EvalFn world entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : DigestWords) (k : Nat),
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P k root (firEncParams P desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨p, d, vp, h1, _, _, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry evN
  obtain ⟨htvrs, hvsOk, hRetFn⟩ :=
    paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
  obtain ⟨k, v, hrun, htvr⟩ :=
    typed_backward_sound fc lw hcore hfun hsz htvrs hvsOk evRoot.toEvalFn
  have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one fc hRetFn htvr
  subst hv1
  exact ⟨p, d, k, hds, hdLt, hKeys, hHints, hrun⟩

/-- **End-to-end `FirPassCompose` Integration (`paramsEntry_backward_firChain_bounded`)**:
composes `paramsEntry_eval_root_N` directly with `FirPassCompose.typed_backward_sound_firChain_bounded`,
discharging the `FuelErase` clock obligation `depth + B ≤ minFuel` and landing on an
accepting run of the pre-pass Fir program `P0`:
`evalCall P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1))`. -/
theorem paramsEntry_backward_firChain_bounded
    {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hcore : coreProgram P4 cert = true) (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : plan.get? root = none) (hexp : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth B : Nat} {ds : List F} {h' : Heap F}
    (hbud : PtrEqClockBudget P4 cert sched h' (some B))
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel : depth + B ≤ minFuel) :
    ∃ (p : VerifyParams) (d : DigestWords) (k : Nat),
      k ≤ depth + B ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      evalCall P0 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      evalCall P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  obtain ⟨htvrs, hvsOk, hRetFn⟩ :=
    paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
  obtain ⟨k, v, v0, hk, hrun4, htvr, h0k, hrel, _, h0Min⟩ :=
    typed_backward_sound_firChain_bounded hc fc lw hcore hfun hsz hplan hexp
      hbud htvrs hvsOk evRoot (by omega)
  have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one fc hRetFn htvr
  subst hv1
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  exact ⟨p, d, k, by omega, hds, hdLt, hKeys, hHints, hrun4, h0k, h0Min⟩

/-! ### Section 7b: External Entry Alias Bridge (`IxVM::verify_claim`) & Zero-Copy Stream Readers -/

/-- **Depth-bounded alias wrapper inversion (`paramsAliasEntry_eval_inv`)**:
any depth-`depth` evaluation of an external 8-word passthrough alias (e.g.
`"IxVM::verify_claim"`) calling `targetQName` (e.g. `"Prog::main0"`) reduces at
strictly smaller call depth `d' < depth` to `EvalFnN world d' targetQName`. -/
theorem paramsAliasEntry_eval_inv {world : World F}
    {aliasName targetQName : String}
    (hAlias : WorldHasFn world aliasName paramsEntryParamNames (paramsAliasBodyF F targetQName))
    {depth : Nat} {ds : List F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world depth aliasName (ds.map .field) h r h') :
    ∃ d' : Nat, d' < depth ∧
      EvalFnN world d' targetQName (ds.map .field) h r h' := by
  obtain ⟨hLen, body⟩ := evalFnN_plain_inv hAlias (isPlainExpr_paramsAliasBodyF F targetQName) ev
  simp only [paramsEntryParamNames, List.length_map, List.length_cons, List.length_nil] at hLen
  rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp only [paramsAliasBodyF, paramsEntryParamNames, List.map,
      List.zip_cons_cons, List.zip_nil_right] at body
    obtain ⟨d', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
      e0, e1, e2, e3, e4, e5, e6, e7, fc⟩ := evalExprN_call8_inv body
    obtain ⟨k0, rfl⟩ := evalExprN_var_inv e0; simp at k0; subst k0
    obtain ⟨k1, rfl⟩ := evalExprN_var_inv e1; simp at k1; subst k1
    obtain ⟨k2, rfl⟩ := evalExprN_var_inv e2; simp at k2; subst k2
    obtain ⟨k3, rfl⟩ := evalExprN_var_inv e3; simp at k3; subst k3
    obtain ⟨k4, rfl⟩ := evalExprN_var_inv e4; simp at k4; subst k4
    obtain ⟨k5, rfl⟩ := evalExprN_var_inv e5; simp at k5; subst k5
    obtain ⟨k6, rfl⟩ := evalExprN_var_inv e6; simp at k6; subst k6
    obtain ⟨k7, rfl⟩ := evalExprN_var_inv e7; simp at k7; subst k7
    exact ⟨d', hlt, fc⟩
  · simp at hLen

/-- **Aliased entry inversion (`paramsAliasEntry_eval_root_N`)**: lifts an accepted evaluation of
`aliasName` (e.g. `"IxVM::verify_claim"`) delegating to `entryName` (e.g. `"Prog::main0"`)
directly to `Prog::f<root>` at strictly smaller call depth `dRoot < depth`. -/
theorem paramsAliasEntry_eval_root_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsReadersWorld world desc)
    {root : FunId} {aliasName entryName : String}
    (hAlias : WorldHasFn world aliasName paramsEntryParamNames (paramsAliasBodyF F entryName))
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    {depth : Nat} {ds : List F} {h' : Heap F}
    (ev : EvalFnN world depth aliasName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : DigestWords) (vp : SourceValue F) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsRel desc h1 p vp ∧
      EvalFnN world dRoot (qualified (funName root))
        (vp :: (digestToFields (F := F) d).map .field) h1 (.field 1) h' := by
  obtain ⟨dInner, hlt1, evInner⟩ := paramsAliasEntry_eval_inv hAlias ev
  obtain ⟨p, d, vp, h1, dRoot, hlt2, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hrw hentry evInner
  exact ⟨p, d, vp, h1, dRoot, Nat.lt_trans hlt2 hlt1, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩

/-- **Aliased end-to-end `FirPassCompose` backward soundness (`paramsAliasEntry_backward_firChain_bounded`)**:
directly lifts an accepted `EvalFnN` derivation of `aliasName` (e.g. `"IxVM::verify_claim"`) through
`entryName` (`"Prog::main0"`) to `evalCall P0 minFuel root (firEncParams P4 desc p :: ...) = .ok (.lit (.nat 1))`. -/
theorem paramsAliasEntry_backward_firChain_bounded
    {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hcore : coreProgram P4 cert = true) (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : plan.get? root = none) (hexp : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    {aliasName entryName : String}
    (hAlias : WorldHasFn world aliasName paramsEntryParamNames (paramsAliasBodyF F entryName))
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth B : Nat} {ds : List F} {h' : Heap F}
    (hbud : PtrEqClockBudget P4 cert sched h' (some B))
    (ev : EvalFnN world depth aliasName (ds.map .field) [] (.tuple []) h')
    (hfuel : depth + B ≤ minFuel) :
    ∃ (p : VerifyParams) (d : DigestWords) (k : Nat),
      k ≤ depth + B ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      evalCall P0 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      evalCall P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨dInner, hlt, evInner⟩ := paramsAliasEntry_eval_inv hAlias ev
  obtain ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun4, h0k, h0Min⟩ :=
    paramsEntry_backward_firChain_bounded hc fc lw hcore hix hfun hsz hplan hexp desc hdesc
      hentry hreaders hbud evInner (by omega)
  exact ⟨p, d, k, by omega, hds, hdLt, hKeys, hHints, hrun4, h0k, h0Min⟩

/-- **Certified soundness of `Prog::_ixvm_read_keyed_bytes_stream_<D>` (depth-indexed)**:
zero-copy `Bytes::Stream` counterpart of `read_keyed_bytes_sound_N`. -/
theorem read_keyed_bytes_stream_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsStreamReadersWorld world desc) :
    ∀ (d : Nat) {vch vi vn r : SourceValue F} {h h' : Heap F},
      EvalFnN world d (qualified (readKeyedBytesStreamName desc)) [vch, vi, vn] h r h' →
      Heap.Extends h h' ∧
      ∃ xs : List (DigestWords × List UInt8),
        (∀ x ∈ xs, digestAllLt32 x.1) ∧ KeyedBytesListStreamRel desc h' xs r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro vch vi vn r h h' ev
    have hPlain : isPlainExpr (qualifyExprF F (readKeyedBytesStreamBody desc)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readKeyedBytesStreamBody desc
    obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readKeyedBytesStream hPlain ev
    simp only [List.zip_cons_cons, List.zip_nil_right] at body
    obtain ⟨vn', hm0, evScrut, hArm⟩ := evalExprN_match_lit_wild_inv body
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrut
    obtain ⟨hlN, hh0⟩ := evalExprN_var_inv evScrut
    subst hm0
    simp at hlN; subst hlN
    rcases hArm with ⟨_, evNil⟩ | ⟨_, evCons⟩
    · have hNil : Heap.Extends h h' ∧
          BoxedValRel desc.bytesList.isPtr
            (fun _ (_ : Unit) w =>
              w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.nilCtor [])
            h' () r := by
        refine evalExprN_wrapStore_inv (fun _ hEq => hEq) (fun v hm evC => ?_) evNil
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs
        exact ⟨Heap.Extends.refl _, rfl⟩
      exact ⟨hNil.1, [], (fun _ hx => nomatch hx), hNil.2⟩
    · simp only [letE, callE, vE, litE, addE, subE,
        qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map, qualifyName_readDigest, qualifyName_readKeyedBytesStream] at evCons
      have hqRbs : qualifyName "IxVMIO::read_byte_stream" = "IxVMIO::read_byte_stream" := by decide
      rw [hqRbs] at evCons
      obtain ⟨vk, h1, evK, b1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨_, _, _, _, _, _, eCh1, eI1, fcK⟩ := evalExprN_call2_inv evK
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh1
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI1
      obtain ⟨ext01, k, hkLt, hkRel⟩ := read_digest_sound_N_core hix hrw.checkU32 hrw.readDigest fcK
      obtain ⟨vOff, vLen, h2, evSpan, b2⟩ := evalExprN_let_tuple2_inv b1
      have hh2 : h2 = h1 := evalExprN_hint_tuple2_var_heap evSpan
      subst h2
      obtain ⟨vS, h3, evS, b3⟩ := evalExprN_let_bind_inv b2
      obtain ⟨_, _, _, _, _, _, _, _, eCh2, eOff, eLen, fcS⟩ := evalExprN_call3_inv evS
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh2
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eOff
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eLen
      obtain ⟨ext13, bs, hsRel, _⟩ := ixvmIo_read_byte_stream_sound hix fcS.toEvalFn
      obtain ⟨vPair, h4, evPair, b4⟩ := evalExprN_let_bind_inv b3
      have hPair : Heap.Extends h3 h4 ∧ KeyedBytesPairStreamRel desc h4 (k, bs) vPair := by
        have evPair' : EvalExprN world d []
            ([("s", vS), ("off", vOff), ("len", vLen), ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.bytesPair.isPtr
              (.construct (dataName desc.bytesPair.dataId) (some []) desc.bytesPair.mkCtor
                [wrapStore desc.bytesPair.fstNeedsPtr (vE "k"),
                 wrapStore desc.bytesPair.sndNeedsPtr (vE "s")]))) h3 vPair h4 :=
          evPair
        refine evalExprN_wrapStore_inv
          (fun ext' ⟨wk, wbs, hw, hk', hbs'⟩ =>
            ⟨wk, wbs, hw,
              BoxedValRel.mono ext' hk' (fun e h' => DigestWordsRel.mono e h'),
              BoxedValRel.mono ext' hbs' (fun e h' => ByteStreamRel.mono e h')⟩)
          (fun v hm evC => ?_) evPair'
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_dataName] at evC
        obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
        cases hargs with | cons evFst t1 =>
        cases t1 with | cons evSnd t2 =>
        cases t2
        rename_i wk h3a wbs
        have hFst : Heap.Extends h3 h3a ∧
            BoxedValRel desc.bytesPair.fstNeedsPtr (DigestWordsRel desc) h3a k wk :=
          evalExprN_wrapStore_var_inv evFst
            (hkRel.mono ext13) (fun e h' => DigestWordsRel.mono e h') (by simp)
        have hSnd : Heap.Extends h3a hm ∧
            BoxedValRel desc.bytesPair.sndNeedsPtr ByteStreamRel hm bs wbs :=
          evalExprN_wrapStore_var_inv evSnd
            (ByteStreamRel.mono hFst.1 hsRel) (fun e h' => ByteStreamRel.mono e h') (by simp)
        exact ⟨hFst.1.trans hSnd.1, wk, wbs, rfl,
          BoxedValRel.mono hSnd.1 hFst.2 (fun e h' => DigestWordsRel.mono e h'), hSnd.2⟩
      obtain ⟨vTl, h5, evTl, b5⟩ := evalExprN_let_bind_inv b4
      obtain ⟨dTl, _, _, _, _, _, _, hlt, eCh3, eAdd, eSub, fcTl⟩ := evalExprN_call3_inv evTl
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eCh3
      obtain ⟨_, _, _, eI3, eLit1a, _⟩ := evalExprN_binary_inv eAdd
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eI3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1a
      obtain ⟨_, _, _, eN3, eLit1b, _⟩ := evalExprN_binary_inv eSub
      obtain ⟨_, rfl⟩ := evalExprN_var_inv eN3
      obtain ⟨_, rfl⟩ := evalExprN_literal_inv eLit1b
      obtain ⟨ext45, xs, hXsLt, hXsRel⟩ := ih dTl hlt fcTl
      have hCons : Heap.Extends h5 h' ∧ KeyedBytesListStreamRel desc h' ((k, bs) :: xs) r := by
        have b5' : EvalExprN world d []
            ([("tl", vTl), ("pair", vPair), ("s", vS), ("off", vOff), ("len", vLen),
              ("k", vk), ("ch", vch), ("i", vi), ("n", vn)])
            (qualifyExprF F (wrapStore desc.bytesList.isPtr
              (.construct (dataName desc.bytesList.dataId) (some []) desc.bytesList.consCtor
                [wrapStore desc.bytesList.headNeedsPtr (vE "pair"),
                 wrapStore desc.bytesList.tailNeedsPtr (vE "tl")]))) h5 r h' :=
          b5
        have hBox : Heap.Extends h5 h' ∧
            BoxedValRel desc.bytesList.isPtr
              (fun h'' (_ : Unit) w => ∃ whd wtl,
                w = .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whd, wtl] ∧
                BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairStreamRel desc) h'' (k, bs) whd ∧
                BoxedValRel desc.bytesList.tailNeedsPtr (KeyedBytesListStreamRel desc) h'' xs wtl)
              h' () r := by
          refine evalExprN_wrapStore_inv
            (fun ext' ⟨whd, wtl, hw, hhd, htl⟩ =>
              ⟨whd, wtl, hw,
                BoxedValRel.mono ext' hhd (fun e h' => KeyedBytesPairStreamRel.mono e h'),
                BoxedValRel.mono ext' htl (fun e h' => KeyedBytesListStreamRel.mono e h')⟩)
            (fun v hm evC => ?_) b5'
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
            qualifyName_dataName] at evC
          obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
          cases hargs with | cons evHd t1 =>
          cases t1 with | cons evTl' t2 =>
          cases t2
          rename_i whd h5a wtl
          have hHd : Heap.Extends h5 h5a ∧
              BoxedValRel desc.bytesList.headNeedsPtr (KeyedBytesPairStreamRel desc) h5a (k, bs) whd :=
            evalExprN_wrapStore_var_inv evHd
              (hPair.2.mono ext45) (fun e h' => KeyedBytesPairStreamRel.mono e h') (by simp)
          have hTl : Heap.Extends h5a hm ∧
              BoxedValRel desc.bytesList.tailNeedsPtr (KeyedBytesListStreamRel desc) hm xs wtl :=
            evalExprN_wrapStore_var_inv evTl'
              (hXsRel.mono hHd.1) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
          exact ⟨hHd.1.trans hTl.1, whd, wtl, rfl,
            BoxedValRel.mono hTl.1 hHd.2 (fun e h' => KeyedBytesPairStreamRel.mono e h'), hTl.2⟩
        exact ⟨hBox.1, hBox.2⟩
      refine ⟨ext01.trans (ext13.trans (hPair.1.trans (ext45.trans hCons.1))),
        (k, bs) :: xs, ?_, hCons.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hkLt
      · exact hXsLt x htl

/-- **Certified soundness of `Prog::_ixvm_read_params_stream_<D>` (depth-indexed)**:
zero-copy `Bytes::Stream` counterpart of `read_params_sound_N`. -/
theorem read_params_stream_sound_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsStreamReadersWorld world desc)
    {d : Nat} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d (qualified (readParamsStreamName desc)) [] h r h') :
    Heap.Extends h h' ∧
    ∃ p : VerifyParams, p.allKeysLt32 ∧ p.allHintsLt56 ∧ ParamsStreamRel desc h' p r := by
  have hPlain : isPlainExpr (qualifyExprF F (readParamsStreamBody desc)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_readParamsStreamBody desc
  obtain ⟨_, body⟩ := evalFnN_plain_inv hrw.readParamsStream hPlain ev
  simp only [readParamsStreamBody, letE, callE, vE, litE,
    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, List.zip_nil_right, qualifyName_readKeyedBytesStream, qualifyName_readKeyedTags] at body
  have hqRbs : qualifyName "IxVMIO::read_byte_stream" = "IxVMIO::read_byte_stream" := by decide
  rw [hqRbs] at body
  -- Channel 0: claim (`Bytes::Stream` directly)
  obtain ⟨vCLen, h1, evCLen, b1⟩ := evalExprN_let_bind_inv body
  have hh1 : h1 = h := evalExprN_hint_lit_heap evCLen; subst h1
  obtain ⟨vClaim, h2, evClaim, b2⟩ := evalExprN_let_bind_inv b1
  obtain ⟨_, _, _, _, hm0a, hm0b, hm0c, _, eC0, eC1, eCL, fcClaim⟩ := evalExprN_call3_inv evClaim
  obtain ⟨_, hh0a⟩ := evalExprN_literal_inv eC0; subst hm0a
  obtain ⟨_, hh0b⟩ := evalExprN_literal_inv eC1; subst hm0b
  obtain ⟨_, hh0c⟩ := evalExprN_var_inv eCL; subst hm0c
  obtain ⟨ext02, claimBs, hClaimRel, _⟩ := ixvmIo_read_byte_stream_sound hix fcClaim.toEvalFn
  -- Channel 2: consts
  obtain ⟨vN1, h3a, evN1, b3a⟩ := evalExprN_let_bind_inv b2
  have hh3a : h3a = h2 := evalExprN_hint_lit_heap evN1; subst h3a
  obtain ⟨vConsts, h3, evConsts, b3⟩ := evalExprN_let_bind_inv b3a
  obtain ⟨_, _, _, _, hm1a, hm1b, hm1c, _, e1a, e1b, e1c, fcConsts⟩ := evalExprN_call3_inv evConsts
  obtain ⟨_, hh1a⟩ := evalExprN_literal_inv e1a; subst hm1a
  obtain ⟨_, hh1b⟩ := evalExprN_literal_inv e1b; subst hm1b
  obtain ⟨_, hh1c⟩ := evalExprN_var_inv e1c; subst hm1c
  obtain ⟨ext23, constsXs, hConstsLt, hConstsRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcConsts
  -- Channel 4: blobs
  obtain ⟨vN2, h4a, evN2, b4a⟩ := evalExprN_let_bind_inv b3
  have hh4a : h4a = h3 := evalExprN_hint_lit_heap evN2; subst h4a
  obtain ⟨vBlobs, h4, evBlobs, b4⟩ := evalExprN_let_bind_inv b4a
  obtain ⟨_, _, _, _, hm2a, hm2b, hm2c, _, e2a, e2b, e2c, fcBlobs⟩ := evalExprN_call3_inv evBlobs
  obtain ⟨_, hh2a⟩ := evalExprN_literal_inv e2a; subst hm2a
  obtain ⟨_, hh2b⟩ := evalExprN_literal_inv e2b; subst hm2b
  obtain ⟨_, hh2c⟩ := evalExprN_var_inv e2c; subst hm2c
  obtain ⟨ext34, blobsXs, hBlobsLt, hBlobsRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcBlobs
  -- Channel 6: roles
  obtain ⟨vN3, h5a, evN3, b5a⟩ := evalExprN_let_bind_inv b4
  have hh5a : h5a = h4 := evalExprN_hint_lit_heap evN3; subst h5a
  obtain ⟨vRoles, h5, evRoles, b5⟩ := evalExprN_let_bind_inv b5a
  obtain ⟨_, _, _, _, hm3a, hm3b, hm3c, _, e3a, e3b, e3c, fcRoles⟩ := evalExprN_call3_inv evRoles
  obtain ⟨_, hh3a'⟩ := evalExprN_literal_inv e3a; subst hm3a
  obtain ⟨_, hh3b⟩ := evalExprN_literal_inv e3b; subst hm3b
  obtain ⟨_, hh3c⟩ := evalExprN_var_inv e3c; subst hm3c
  obtain ⟨ext45, rolesXs, hRolesLt, hRolesRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcRoles
  -- Channel 1: trees
  obtain ⟨vN4, h6a, evN4, b6a⟩ := evalExprN_let_bind_inv b5
  have hh6a : h6a = h5 := evalExprN_hint_lit_heap evN4; subst h6a
  obtain ⟨vTrees, h6, evTrees, b6⟩ := evalExprN_let_bind_inv b6a
  obtain ⟨_, _, _, _, hm4a, hm4b, hm4c, _, e4a, e4b, e4c, fcTrees⟩ := evalExprN_call3_inv evTrees
  obtain ⟨_, hh4aa⟩ := evalExprN_literal_inv e4a; subst hm4a
  obtain ⟨_, hh4bb⟩ := evalExprN_literal_inv e4b; subst hm4b
  obtain ⟨_, hh4cc⟩ := evalExprN_var_inv e4c; subst hm4c
  obtain ⟨ext56, treesXs, hTreesLt, hTreesRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcTrees
  -- Channel 3: hints
  obtain ⟨vN5, h7a, evN5, b7a⟩ := evalExprN_let_bind_inv b6
  have hh7a : h7a = h6 := evalExprN_hint_lit_heap evN5; subst h7a
  obtain ⟨vHints, h7, evHints, b7⟩ := evalExprN_let_bind_inv b7a
  obtain ⟨_, _, _, _, hm5a, hm5b, hm5c, _, e5a, e5b, e5c, fcHints⟩ := evalExprN_call3_inv evHints
  obtain ⟨_, hh5aa⟩ := evalExprN_literal_inv e5a; subst hm5a
  obtain ⟨_, hh5bb⟩ := evalExprN_literal_inv e5b; subst hm5b
  obtain ⟨_, hh5cc⟩ := evalExprN_var_inv e5c; subst hm5c
  obtain ⟨ext67, hintsXs, hHintsLt, hHintsTag, hHintsRel⟩ :=
    read_keyed_tags_sound_N_core hix hrw.checkU32 hrw.readDigest hrw.readKeyedTags _ fcHints
  -- Channel 7: advice
  obtain ⟨vN6, h8a, evN6, b8a⟩ := evalExprN_let_bind_inv b7
  have hh8a : h8a = h7 := evalExprN_hint_lit_heap evN6; subst h8a
  obtain ⟨vAdvice, h8, evAdvice, b8⟩ := evalExprN_let_bind_inv b8a
  obtain ⟨_, _, _, _, hm6a, hm6b, hm6c, _, e6a, e6b, e6c, fcAdvice⟩ := evalExprN_call3_inv evAdvice
  obtain ⟨_, hh6aa⟩ := evalExprN_literal_inv e6a; subst hm6a
  obtain ⟨_, hh6bb⟩ := evalExprN_literal_inv e6b; subst hm6b
  obtain ⟨_, hh6cc⟩ := evalExprN_var_inv e6c; subst hm6c
  obtain ⟨ext78, adviceXs, hAdviceLt, hAdviceRel⟩ := read_keyed_bytes_stream_sound_N hix hrw _ fcAdvice
  -- Assemble `VerifyParams`
  let p : VerifyParams :=
    { claim := claimBs, consts := constsXs, blobs := blobsXs, roles := rolesXs,
      trees := treesXs, hints := hintsXs, advice := adviceXs }
  have ext28 : Heap.Extends h2 h8 := ext23.trans (ext34.trans (ext45.trans (ext56.trans (ext67.trans ext78))))
  have ext38 : Heap.Extends h3 h8 := ext34.trans (ext45.trans (ext56.trans (ext67.trans ext78)))
  have ext48 : Heap.Extends h4 h8 := ext45.trans (ext56.trans (ext67.trans ext78))
  have ext58 : Heap.Extends h5 h8 := ext56.trans (ext67.trans ext78)
  have ext68 : Heap.Extends h6 h8 := ext67.trans ext78
  have hP : Heap.Extends h8 h' ∧ ParamsStreamRel desc h' p r := by
    have b8' : EvalExprN world d []
        ([("fAdvice", vAdvice), ("nAdvice", vN6), ("fHints", vHints), ("nHints", vN5),
          ("fTrees", vTrees), ("nTrees", vN4), ("fRoles", vRoles), ("nRoles", vN3),
          ("fBlobs", vBlobs), ("nBlobs", vN2), ("fConsts", vConsts), ("nConsts", vN1),
          ("fClaim", vClaim), ("claimLen", vCLen)])
        (qualifyExprF F (wrapStore desc.params.isPtr
          (.construct (dataName desc.params.dataId) (some []) desc.params.mkCtor
            [wrapStore desc.params.claimNeedsPtr (vE "fClaim"),
             wrapStore desc.params.constsNeedsPtr (vE "fConsts"),
             wrapStore desc.params.blobsNeedsPtr (vE "fBlobs"),
             wrapStore desc.params.rolesNeedsPtr (vE "fRoles"),
             wrapStore desc.params.treesNeedsPtr (vE "fTrees"),
             wrapStore desc.params.hintsNeedsPtr (vE "fHints"),
             wrapStore desc.params.adviceNeedsPtr (vE "fAdvice")]))) h8 r h' :=
      b8
    refine evalExprN_wrapStore_inv
      (fun ext' ⟨w0, w1, w2, w3, w4, w5, w6, hw, r0, r1, r2, r3, r4, r5, r6⟩ =>
        ⟨w0, w1, w2, w3, w4, w5, w6, hw,
          BoxedValRel.mono ext' r0 (fun e h' => ByteStreamRel.mono e h'),
          BoxedValRel.mono ext' r1 (fun e h' => KeyedBytesListStreamRel.mono e h'),
          BoxedValRel.mono ext' r2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
          BoxedValRel.mono ext' r3 (fun e h' => KeyedBytesListStreamRel.mono e h'),
          BoxedValRel.mono ext' r4 (fun e h' => KeyedBytesListStreamRel.mono e h'),
          BoxedValRel.mono ext' r5 (fun e h' => KeyedTagsListRel.mono e h'),
          BoxedValRel.mono ext' r6 (fun e h' => KeyedBytesListStreamRel.mono e h')⟩)
      (fun v hm evC => ?_) b8'
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      qualifyName_dataName] at evC
    obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv evC
    cases hargs with | cons e0 t0 =>
    cases t0 with | cons e1 t1 =>
    cases t1 with | cons e2 t2 =>
    cases t2 with | cons e3 t3 =>
    cases t3 with | cons e4 t4 =>
    cases t4 with | cons e5 t5 =>
    cases t5 with | cons e6 t6 =>
    cases t6
    rename_i w0 ha0 w1 ha1 w2 ha2 w3 ha3 w4 ha4 w5 ha5 w6
    have r0 := evalExprN_wrapStore_var_inv e0
      (ByteStreamRel.mono ext28 hClaimRel) (fun e h' => ByteStreamRel.mono e h') (by simp)
    have r1 := evalExprN_wrapStore_var_inv e1
      (hConstsRel.mono (ext38.trans r0.1)) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have r2 := evalExprN_wrapStore_var_inv e2
      (hBlobsRel.mono (ext48.trans (r0.1.trans r1.1))) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have r3 := evalExprN_wrapStore_var_inv e3
      (hRolesRel.mono (ext58.trans (r0.1.trans (r1.1.trans r2.1)))) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have r4 := evalExprN_wrapStore_var_inv e4
      (hTreesRel.mono (ext68.trans (r0.1.trans (r1.1.trans (r2.1.trans r3.1))))) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have r5 := evalExprN_wrapStore_var_inv e5
      (hHintsRel.mono (ext78.trans (r0.1.trans (r1.1.trans (r2.1.trans (r3.1.trans r4.1)))))) (fun e h' => KeyedTagsListRel.mono e h') (by simp)
    have r6 := evalExprN_wrapStore_var_inv e6
      (hAdviceRel.mono (r0.1.trans (r1.1.trans (r2.1.trans (r3.1.trans (r4.1.trans r5.1)))))) (fun e h' => KeyedBytesListStreamRel.mono e h') (by simp)
    have ex56 := r6.1
    have ex46 := r5.1.trans ex56
    have ex36 := r4.1.trans ex46
    have ex26 := r3.1.trans ex36
    have ex16 := r2.1.trans ex26
    have ex06 := r1.1.trans ex16
    exact ⟨r0.1.trans ex06, w0, w1, w2, w3, w4, w5, w6, rfl,
      BoxedValRel.mono ex06 r0.2 (fun e h' => ByteStreamRel.mono e h'),
      BoxedValRel.mono ex16 r1.2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
      BoxedValRel.mono ex26 r2.2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
      BoxedValRel.mono ex36 r3.2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
      BoxedValRel.mono ex46 r4.2 (fun e h' => KeyedBytesListStreamRel.mono e h'),
      BoxedValRel.mono ex56 r5.2 (fun e h' => KeyedTagsListRel.mono e h'),
      r6.2⟩
  exact ⟨ext02.trans (ext28.trans hP.1), p,
    ⟨hConstsLt, hBlobsLt, hRolesLt, hTreesLt, hHintsLt, hAdviceLt⟩, hHintsTag, hP.2⟩

/-- **Zero-copy `Bytes::Stream` entry inversion (`paramsEntry_stream_eval_root_N`)**:
extracts `p : VerifyParams` (`ParamsStreamRel`), `< 2^32` digest `d`, and a strictly smaller
call-depth derivation `EvalFnN world dRoot (qualified (funName root)) ... (.field 1) h'`. -/
theorem paramsEntry_stream_eval_root_N {world : World F} (hix : IxVMIOWorld world)
    {desc : ParamsDesc} (hrw : ParamsStreamReadersWorld world desc)
    {root : FunId} {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (qualifyExprF F (paramsEntryStreamBody desc (funName root))))
    {depth : Nat} {ds : List F} {h' : Heap F}
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h') :
    ∃ (p : VerifyParams) (d : DigestWords) (vp : SourceValue F) (h1 : Heap F) (dRoot : Nat),
      dRoot < depth ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsStreamRel desc h1 p vp ∧
      EvalFnN world dRoot (qualified (funName root))
        (vp :: (digestToFields (F := F) d).map .field) h1 (.field 1) h' := by
  have hPlain : isPlainExpr (qualifyExprF F (paramsEntryStreamBody desc (funName root))) = true := by
    rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_paramsEntryStreamBody desc (funName root)
  obtain ⟨hLen, body⟩ := evalFnN_plain_inv hentry hPlain ev
  simp only [paramsEntryParamNames, List.length_map, List.length_cons, List.length_nil] at hLen
  rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp only [paramsEntryStreamBody, paramsEntryParamNames, letE, seqE, callE, vE, litE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, List.zip_cons_cons, List.zip_nil_right, qualifyName_readParamsStream,
      qualifyName_checkU32, qualifyName_funName, Nat.cast_one] at body
    obtain ⟨vp, h1, evP, b0⟩ := evalExprN_let_bind_inv body
    obtain ⟨_, _, fcP⟩ := evalExprN_call0_inv evP
    obtain ⟨_, p, hKeys, hHints, hPRel⟩ := read_params_stream_sound_N hix hrw fcP
    obtain ⟨vu0, _, ev0, b1⟩ := evalExprN_let_bind_inv b0
    obtain ⟨_, vArg0, _, _, e0, fc0⟩ := evalExprN_call1_inv ev0
    obtain ⟨hl0, rfl⟩ := evalExprN_var_inv e0; simp at hl0; subst vArg0
    obtain ⟨rfl, n0, hn0, hx0, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc0
    injection hx0 with hx0; subst hx0
    obtain ⟨vu1, _, ev1, b2⟩ := evalExprN_let_bind_inv b1
    obtain ⟨_, vArg1, _, _, e1, fc1⟩ := evalExprN_call1_inv ev1
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv e1; simp at hl1; subst vArg1
    obtain ⟨rfl, n1, hn1, hx1, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc1
    injection hx1 with hx1; subst hx1
    obtain ⟨vu2, _, ev2, b3⟩ := evalExprN_let_bind_inv b2
    obtain ⟨_, vArg2, _, _, e2, fc2⟩ := evalExprN_call1_inv ev2
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2; simp at hl2; subst vArg2
    obtain ⟨rfl, n2, hn2, hx2, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc2
    injection hx2 with hx2; subst hx2
    obtain ⟨vu3, _, ev3, b4⟩ := evalExprN_let_bind_inv b3
    obtain ⟨_, vArg3, _, _, e3, fc3⟩ := evalExprN_call1_inv ev3
    obtain ⟨hl3, rfl⟩ := evalExprN_var_inv e3; simp at hl3; subst vArg3
    obtain ⟨rfl, n3, hn3, hx3, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc3
    injection hx3 with hx3; subst hx3
    obtain ⟨vu4, _, ev4, b5⟩ := evalExprN_let_bind_inv b4
    obtain ⟨_, vArg4, _, _, e4, fc4⟩ := evalExprN_call1_inv ev4
    obtain ⟨hl4, rfl⟩ := evalExprN_var_inv e4; simp at hl4; subst vArg4
    obtain ⟨rfl, n4, hn4, hx4, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc4
    injection hx4 with hx4; subst hx4
    obtain ⟨vu5, _, ev5, b6⟩ := evalExprN_let_bind_inv b5
    obtain ⟨_, vArg5, _, _, e5, fc5⟩ := evalExprN_call1_inv ev5
    obtain ⟨hl5, rfl⟩ := evalExprN_var_inv e5; simp at hl5; subst vArg5
    obtain ⟨rfl, n5, hn5, hx5, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc5
    injection hx5 with hx5; subst hx5
    obtain ⟨vu6, _, ev6, b7⟩ := evalExprN_let_bind_inv b6
    obtain ⟨_, vArg6, _, _, e6, fc6⟩ := evalExprN_call1_inv ev6
    obtain ⟨hl6, rfl⟩ := evalExprN_var_inv e6; simp at hl6; subst vArg6
    obtain ⟨rfl, n6, hn6, hx6, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc6
    injection hx6 with hx6; subst hx6
    obtain ⟨vu7, _, ev7, b8⟩ := evalExprN_let_bind_inv b7
    obtain ⟨_, vArg7, _, _, e7, fc7⟩ := evalExprN_call1_inv ev7
    obtain ⟨hl7, rfl⟩ := evalExprN_var_inv e7; simp at hl7; subst vArg7
    obtain ⟨rfl, n7, hn7, hx7, rfl⟩ := checkU32_sound_N_core hix hrw.checkU32 fc7
    injection hx7 with hx7; subst hx7
    obtain ⟨vr, h2, evRoot, b9⟩ := evalExprN_let_bind_inv b8
    obtain ⟨dRoot, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt,
      erP, er0, er1, er2, er3, er4, er5, er6, er7, fcRoot⟩ := evalExprN_call9_inv evRoot
    obtain ⟨kP, rfl⟩ := evalExprN_var_inv erP; simp at kP; subst kP
    obtain ⟨k0, rfl⟩ := evalExprN_var_inv er0; simp at k0; subst k0
    obtain ⟨k1, rfl⟩ := evalExprN_var_inv er1; simp at k1; subst k1
    obtain ⟨k2, rfl⟩ := evalExprN_var_inv er2; simp at k2; subst k2
    obtain ⟨k3, rfl⟩ := evalExprN_var_inv er3; simp at k3; subst k3
    obtain ⟨k4, rfl⟩ := evalExprN_var_inv er4; simp at k4; subst k4
    obtain ⟨k5, rfl⟩ := evalExprN_var_inv er5; simp at k5; subst k5
    obtain ⟨k6, rfl⟩ := evalExprN_var_inv er6; simp at k6; subst k6
    obtain ⟨k7, rfl⟩ := evalExprN_var_inv er7; simp at k7; subst k7
    obtain ⟨_, h3, evAssert, evUnit⟩ := evalExprN_let_wildcard_inv b9
    obtain ⟨_, _, eR, eLit1, _⟩ := evalExprN_assertEq_inv evAssert
    obtain ⟨hlR, rfl⟩ := evalExprN_var_inv eR; simp at hlR; subst hlR
    obtain ⟨hVrEq, rfl⟩ := evalExprN_literal_inv eLit1
    subst hVrEq
    obtain ⟨_, rfl⟩ := evalExprN_tuple0_inv evUnit
    let dig : DigestWords := { w0 := n0, w1 := n1, w2 := n2, w3 := n3,
                               w4 := n4, w5 := n5, w6 := n6, w7 := n7 }
    exact ⟨p, dig, vp, _, dRoot, hlt, rfl, ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩,
      hKeys, hHints, hPRel, fcRoot⟩
  · simp at hLen

end ReaderSoundness

/-! ## Section 8: Sanity `#guard`s & Exact Axiom Fences -/

#guard isPlainExpr checkU32Body == true
#guard isPlainExpr (paramsAliasBodyF Nat "Prog::main0") == true
#guard (paramsReaderFns default).length == 6
#guard (paramsStreamReaderFns default).length == 5
#guard digestToNats { w0 := 0, w1 := 1, w2 := 2, w3 := 3, w4 := 4, w5 := 5, w6 := 6, w7 := 7 } ==
  [0, 1, 2, 3, 4, 5, 6, 7]
#guard paramsEntryParamNames.length == 8

/-- info: 'IxCC.AiurBackend.ParamsEntry.read_keyed_bytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_keyed_bytes_sound

/-- info: 'IxCC.AiurBackend.ParamsEntry.read_keyed_tags_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_keyed_tags_sound

/-- info: 'IxCC.AiurBackend.ParamsEntry.read_params_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_params_sound

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_backward_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramsEntry_backward_bounded

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_backward_bounded_noPtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_bounded_noPtrEq

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramsEntry_backward

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_backward_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_firChain_bounded

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsAliasEntry_backward_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsAliasEntry_backward_firChain_bounded

/-- info: 'IxCC.AiurBackend.ParamsEntry.read_params_stream_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_params_stream_sound_N

/-- info: 'IxCC.AiurBackend.ParamsEntry.paramsEntry_stream_eval_root_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_stream_eval_root_N

end IxCC.AiurBackend.ParamsEntry
