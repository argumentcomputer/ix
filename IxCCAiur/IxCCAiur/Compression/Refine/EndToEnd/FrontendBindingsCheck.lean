import IxCCAiur.Compression.Refine.EndToEnd.StreamHashChecks
import IxCCAiur.Compression.Refine.EndToEnd.StreamSlotCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamBytes
import IxCCAiur.Driver

/-! # Polymorphic Executable Binding Checker for Frontend Circuits

Executable certificate checks and untrusted structural discovery for the
frontend intrinsic bindings (`blake3.hash_words` and `ixvm.bytes.digest_words_eq`)
linked with `inlineFuse = false`, `constFold = false`, `streamElim = false`,
and `byteListElim = false`, directly against `s.world`
(`l.prepared.environment.source.world`).

Every check is polymorphic over arbitrary `FunId`, `DataId`, `CtorInfo`,
`CtorKey`, and `EnumId` (no hardcoded IDs) and supports both 2-constructor
enum Booleans and unboxed `.field` Booleans. Soundness proofs live in
`IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsSound`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.FrontendBindings

open IxCC.Fir (Program FunId CtorInfo Code)
open IxCC.Fir.Shape (ShapeCert)
open BigNatLower (BigNatPlan)

/-! ## Section 1: Polymorphic Binding Candidate Structures -/

/-- Boolean output layout candidate for `ixvm.bytes.digest_words_eq`:
either an unboxed `.nat bound` (`Field` `0`/`1`, `2 ≤ bound`) or a 2-constructor
0-field enum `ind` at constructor-table indices `(idxFalse, idxTrue)`. -/
inductive BoolOutCand where
  | field (bound : Nat)
  | ofEnum (ind : IxCC.Src.CId) (idxFalse idxTrue : Nat)

/-- Target `TypedRep.Rep` corresponding to a `BoolOutCand`. -/
def BoolOutCand.rep : BoolOutCand → TypedRep.Rep
  | .field b => .nat b
  | .ofEnum ind _ _ => .enum ind

/-- Whether the FIR function returns raw `Nat` `0`/`1` (`true`) or `Bool` constructors (`false`). -/
def BoolOutCand.asFieldNat : BoolOutCand → Bool
  | .field _ => true
  | .ofEnum _ _ _ => false

/-- Expected Formal Aiur result wrapper matching `CodecBytesBoundSound.BoolOutLayout.wrapExpr`. -/
def BoolOutCand.wrapExpr {F : Type} [Field F] (cFalse cTrue : CtorInfo)
    (e : Aiur.Generic.Expr F) : BoolOutCand → Aiur.Generic.Expr F
  | .field _ => e
  | .ofEnum ind idxFalse idxTrue =>
    .matchValue e
      [ (.literal (0 : F), .construct (TypedRep.enumQName ind) (some [])
          (Lower.ctorNameOf idxFalse cFalse.key) [])
      , (.wildcard, .construct (TypedRep.enumQName ind) (some [])
          (Lower.ctorNameOf idxTrue cTrue.key) []) ]

/-- Candidate certificate for a `blake3.hash_words` binding at arbitrary `fid`. -/
structure HashWordsCand where
  fid : FunId
  argNm : String
  cand : StreamHashWords.Candidate

/-- Candidate certificate for an `ixvm.bytes.digest_words_eq` binding at arbitrary `fid`. -/
structure DigestWordsEqCand where
  fid : FunId
  aNm : String
  bNm : String
  dIn : Nat
  cIn : CtorInfo
  idxIn : Nat
  bound : Nat
  cFalse : CtorInfo
  cTrue : CtorInfo
  boolOut : BoolOutCand

/-- Extensible tagged union of supported frontend intrinsic binding candidates. -/
inductive FrontendBindingCand where
  | hashWords (c : HashWordsCand)
  | digestWordsEq (c : DigestWordsEqCand)

/-- Target `FunId` covered by a `FrontendBindingCand`. -/
def FrontendBindingCand.fid : FrontendBindingCand → FunId
  | .hashWords c => c.fid
  | .digestWordsEq c => c.fid

/-! ## Section 2: Executable Source, Layout & Binding Checkers -/

/-- Check that `s.program` binds monomorphic function `name` with exact parameter
names `params` and body `body` (matching `World.worldHasFn_of_check`). -/
def checkSourceFn {F : Type} [DecidableEq F] (s : Aiur.Generic.Source F)
    (name : String) (params : List String) (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? name with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == params) && (f.body == body)
  | none => false

/-- Expected prepared Aiur body of a `blake3.hash_words` wrapper linked with
`streamElim = false`, `byteListElim = false`, `inlineFuse = false`. -/
def hashWordsBody (F : Type) [Field F] (c : HashWordsCand) : Aiur.Generic.Expr F :=
  let dIn := StreamHashWords.byteDesc c.cand
  let dOut := StreamHashWords.digestDesc c.cand
  .letValue (.bind "_b3_ws")
    (.call "Blake3::pack_digest" (some [])
      [.call "Blake3::hash" (some [])
        [.call (Lower.qualified (WitnessIO.dataByteListToStreamName dIn)) (some []) [.var c.argNm]]])
    (Lower.qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dOut "_b3_ws"))

/-- Expected prepared Aiur body of an `ixvm.bytes.digest_words_eq` wrapper matching
`CodecBytesBoundSound.bytesDigestWordsEqBody` (boxed or unboxed `DigestWords`, enum or field `Bool`). -/
def digestWordsEqBody (F : Type) [Field F] (P : Program) (cert : ShapeCert)
    (c : DigestWordsEqCand) : Aiur.Generic.Expr F :=
  c.boolOut.wrapExpr c.cFalse c.cTrue <|
    CodecBytesBoundSound.unpackDigestWordsBody c.dIn (Lower.ctorNameOf c.idxIn c.cIn.key)
      (TypedRep.dataIsPtr P cert (TypedRep.scanFeatures P) c.dIn) "a" (.var c.aNm) fun ea =>
    CodecBytesBoundSound.unpackDigestWordsBody c.dIn (Lower.ctorNameOf c.idxIn c.cIn.key)
      (TypedRep.dataIsPtr P cert (TypedRep.scanFeatures P) c.dIn) "b" (.var c.bNm) fun eb =>
    .call "BytesPrim::digest_words_eq" (some []) [ea, eb]

/-- Polymorphic check for a single-constructor 8-word `DigestWordsInLayout`
(supporting arbitrary `dIn`, `cIn`, `idx`, and `bound ≥ 2^32`). -/
def checkDigestIn (P : Program) (cert : ShapeCert)
    (dIn : Nat) (cIn : CtorInfo) (idx : Nat) (bound : Nat) : Bool :=
  match cert.data? dIn, P.ctors[idx]? with
  | some D, some e =>
    match D.ctors with
    | [(key, fl)] =>
      decide (key = cIn.key ∧ e.key = key ∧ e.arity = 8 ∧ fl.length = 8 ∧
        Aiur.Library.U32.base ≤ bound) &&
      fl.all fun sh => TypedRep.repOf P cert (TypedRep.scanFeatures P) sh == .nat bound
    | _ => false
  | _, _ => false

/-- Polymorphic check for `BoolOutLayout` supporting both unboxed `.field` (`2 ≤ b`)
and 2-constructor 0-field `.ofEnum` Boolean representations. -/
def checkBoolOut (P : Program) (cert : ShapeCert) (cFalse cTrue : CtorInfo) :
    BoolOutCand → Bool
  | .field b => decide (2 ≤ b)
  | .ofEnum ind idxFalse idxTrue =>
    match cert.enum? ind, P.ctors[idxFalse]?, P.ctors[idxTrue]? with
    | some ks, some ef, some et =>
      decide (cFalse.key ∈ ks ∧ cTrue.key ∈ ks ∧
        ef.key = cFalse.key ∧ et.key = cTrue.key ∧
        ef.arity = 0 ∧ et.arity = 0)
    | _, _, _ => false

/-- Check the FIR body of `ixvm.bytes.digest_words_eq`: accepts both the compiler-emitted
short-circuiting `StreamBytes.compareCode` (for enum `Bool`) and the canonical
`CertifiedBindings23Concrete.firCodeDigestWordsEq` (for either enum or field `Bool`). -/
def checkDigestWordsEqBody (c : DigestWordsEqCand) (body : Code) : Bool :=
  Driver.firCodeEq body
    (CertifiedBindings23Concrete.firCodeDigestWordsEq c.cIn.key c.cFalse c.cTrue c.boolOut.asFieldNat) ||
  (!c.boolOut.asFieldNat &&
    Driver.firCodeEq body (StreamBytes.compareCode c.cIn.key c.cFalse c.cTrue 8))

/-- Complete executable check for a `blake3.hash_words` binding directly in `s.world`. -/
def checkHashWordsBinding {F : Type} [Field F] [DecidableEq F]
    (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Aiur.Generic.Source F) (c : HashWordsCand) : Bool :=
  let dIn := StreamHashWords.byteDesc c.cand
  let toStreamNm := WitnessIO.dataByteListToStreamName dIn
  Lower.allDistinct (P.ctors.map (·.key)) &&
  !TypedRep.dataIsPtr P cert (TypedRep.scanFeatures P) c.cand.dOut &&
  !Lower.hasDoubleColon toStreamNm.toList &&
  Blake3Spec.checkBlake3World s &&
  WitnessIO.checkIxvmIOFunctions s &&
  StreamHashWords.checkInput P cert c.cand &&
  StreamHashWords.checkOutput P cert c.cand &&
  StreamHashWords.checkSlots P cert plan c.fid c.cand.dByte c.cand.dOut &&
  StreamHashWords.checkImplementation P c.fid c.cand.layout c.cand.round &&
  checkSourceFn s (Lower.qualified toStreamNm) ["xs"]
    (Lower.qualifyExprF F (WitnessIO.dataByteListToStreamBody dIn)) &&
  checkSourceFn s (Lower.qualified (Lower.funName c.fid)) [c.argNm]
    (hashWordsBody F c)

/-- Complete executable check for an `ixvm.bytes.digest_words_eq` binding directly in `s.world`. -/
def checkDigestWordsEqBinding {F : Type} [Field F] [DecidableEq F]
    (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Aiur.Generic.Source F) (c : DigestWordsEqCand) : Bool :=
  match P.fun? c.fid with
  | none => false
  | some fd =>
    BytesPrimSpec.checkBytesPrimWorld s &&
    StreamHashWords.checkBoolPins P c.cFalse c.cTrue &&
    checkDigestIn P cert c.dIn c.cIn c.idxIn c.bound &&
    checkBoolOut P cert c.cFalse c.cTrue c.boolOut &&
    decide (c.aNm ≠ c.bNm ∧ c.bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}") &&
    StreamBindings.checkBigSlotBridge P cert plan [c.dIn] c.fid &&
    BoundLink.funParamReps P cert c.fid fd == [.data c.dIn, .data c.dIn] &&
    BoundLink.funRetRep P cert c.fid == c.boolOut.rep &&
    fd.params.map Prod.fst == [0, 1] &&
    checkDigestWordsEqBody c fd.body &&
    checkSourceFn s (Lower.qualified (Lower.funName c.fid)) [c.aNm, c.bNm]
      (digestWordsEqBody F P cert c)

/-- Dispatch a single `FrontendBindingCand` to its corresponding executable checker. -/
def checkFrontendBinding {F : Type} [Field F] [DecidableEq F]
    (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Aiur.Generic.Source F) : FrontendBindingCand → Bool
  | .hashWords c => checkHashWordsBinding P cert plan s c
  | .digestWordsEq c => checkDigestWordsEqBinding P cert plan s c

/-- Verify that every `f ∈ boundFids` is covered by a candidate in `cands` and that
every candidate passes its binding check against `(P, cert, plan, s)`. -/
def checkFrontendBindings {F : Type} [Field F] [DecidableEq F]
    (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Aiur.Generic.Source F) (boundFids : List FunId)
    (cands : List FrontendBindingCand) : Bool :=
  boundFids.all (fun f => cands.any fun c => c.fid == f) &&
  cands.all (checkFrontendBinding P cert plan s)

/-! ## Section 3: Untrusted Structural Discovery & Driver Entry Point -/

private def stripBinds : Code → Code
  | .bind _ _ k => stripBinds k
  | c => c

private def firstCall? : Code → Option FunId
  | .bind _ (.call f _) _ => some f
  | .bind _ _ k => firstCall? k
  | _ => none

/-- Untrusted structural discovery of a `blake3.hash_words` binding candidate from
the linked FIR program, shape certificate, and prepared Aiur source. -/
def discoverHashWords {F : Type} [DecidableEq F] (P : Program) (cert : ShapeCert)
    (s : Aiur.Generic.Source F) (fid : FunId) : Option HashWordsCand :=
  match s.program.findFunction? (Lower.qualified (Lower.funName fid)), P.fun? fid with
  | some fnSrc, some fdHash =>
    match fnSrc.params with
    | [(argNm, _)] =>
      match BoundLink.funParamReps P cert fid fdHash, BoundLink.funRetRep P cert fid with
      | [.data dByte], .data dOut =>
        match fdHash.body with
        | .bind _ (.ctor cd _) (.bind _ (.ctor sn _) (.tcall loop _)) =>
          match P.fun? loop with
          | some fdLoop =>
            match fdLoop.body with
            | .case _
                [.mk z (.bind _ (.ctor cb _) (.bind _ (.call fallback _) _)),
                 .mk u (.bind _ _ succBody)] _ =>
              match firstCall? succBody, stripBinds succBody with
              | some take,
                .case _
                  [.mk _ (.bind _ _ (.case _ [.mk cfKey fCode, .mk ctKey _] _)),
                   .mk ccKey (.bind _ _ (.case _ [_, .mk _ chunkC] _))] _ =>
                match fCode, chunkC with
                | .case _ [.mk _ (.tcall comp _),
                           .mk _ (.bind _ _ (.bind _ _ (.bind _ _ (.tcall finish _))))] _,
                  .bind _ (.call _ _) (.bind _ _ (.bind _ (.call merge _) _)) =>
                  match P.fun? take, P.fun? merge, P.fun? comp with
                  | some fdTake, some fdMerge, some fdComp =>
                    match fdTake.body, fdMerge.body, firstCall? fdComp.body with
                    | .case _ [.mk _ (.bind _ (.ctor cn _) (.bind _ (.ctor cw _) _)), _] _,
                      .case _ [.mk _ (.bind _ _ (.bind _ (.ctor sc _) _)), _] _,
                      some round =>
                      match P.ctorInfo? ccKey, P.ctorInfo? cfKey, P.ctorInfo? ctKey,
                            cert.data? dOut with
                      | some cc, some cf, some ct, some DOut =>
                        match DOut.ctors with
                        | [(_, sh0 :: _)] =>
                          match TypedRep.repOf P cert (TypedRep.scanFeatures P) sh0 with
                          | .nat bound =>
                            let idxNil := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == cn.key
                            let idxCons := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == cc.key
                            let idxOut := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == cd.key
                            let layout : StreamBlake.Layout :=
                              { cn, cc, cf, ct, sn, sc, cd, cb, cw, z, u,
                                hash := fid, loop, take, comp, merge, finish, fallback }
                            let cand : StreamHashWords.Candidate :=
                              { layout, round, dByte, dOut, idxNil, idxCons, idxOut, bound }
                            some { fid, argNm, cand }
                          | _ => none
                        | _ => none
                      | _, _, _, _ => none
                    | _, _, _ => none
                  | _, _, _ => none
                | _, _ => none
              | _, _ => none
            | _ => none
          | none => none
        | _ => none
      | _, _ => none
    | _ => none
  | _, _ => none

/-- Untrusted structural discovery of an `ixvm.bytes.digest_words_eq` binding candidate from
the linked FIR program, shape certificate, and prepared Aiur source. -/
def discoverDigestWordsEq {F : Type} [DecidableEq F] (P : Program) (cert : ShapeCert)
    (s : Aiur.Generic.Source F) (fid : FunId) : Option DigestWordsEqCand :=
  match s.program.findFunction? (Lower.qualified (Lower.funName fid)), P.fun? fid with
  | some fnSrc, some fd =>
    match fnSrc.params with
    | [(aNm, _), (bNm, _)] =>
      match BoundLink.funParamReps P cert fid fd with
      | [.data dIn, .data dIn2] =>
        if dIn != dIn2 then none
        else
          match cert.data? dIn, P.known.boolFalse, P.known.boolTrue with
          | some DIn, some kFalse, some kTrue =>
            match DIn.ctors, P.ctorInfo? kFalse, P.ctorInfo? kTrue with
            | [(keyIn, sh0 :: _)], some cFalse, some cTrue =>
              match P.ctorInfo? keyIn, TypedRep.repOf P cert (TypedRep.scanFeatures P) sh0 with
              | some cIn, .nat bound =>
                let idxIn := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == keyIn
                let boolOut? : Option BoolOutCand :=
                  match BoundLink.funRetRep P cert fid with
                  | .nat b => some (.field b)
                  | .enum ind =>
                    let idxFalse := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == cFalse.key
                    let idxTrue := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == cTrue.key
                    some (.ofEnum ind idxFalse idxTrue)
                  | _ => none
                match boolOut? with
                | some boolOut =>
                  some { fid, aNm, bNm, dIn, cIn, idxIn, bound, cFalse, cTrue, boolOut }
                | none => none
              | _, _ => none
            | _, _, _ => none
          | _, _, _ => none
      | _ => none
    | _ => none
  | _, _ => none

/-- Untrusted discovery of all supported frontend intrinsic binding candidates for `l`.
Inspects `l.linkedBindings`, `l.boundFunIds`, `l.firWork`, `l.lowered.cert`, and
`l.prepared.environment.source` with zero hardcoded `FunId`/`DataId`/`CtorKey`/`EnumId`s. -/
def discoverFrontendBindings (l : Driver.TypedLinked) : List FrontendBindingCand :=
  let P := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let s := l.prepared.environment.source
  l.boundFunIds.filterMap fun fid =>
    match l.linkedBindings.find? (fun b => b.1 == Lower.funName fid) with
    | some (_, "blake3.hash_words", _) =>
      (discoverHashWords P cert s fid).map FrontendBindingCand.hashWords
    | some (_, "ixvm.bytes.digest_words_eq", _) =>
      (discoverDigestWordsEq P cert s fid).map FrontendBindingCand.digestWordsEq
    | some (_, _, _) => none
    | none =>
      ((discoverHashWords P cert s fid).map FrontendBindingCand.hashWords).orElse fun _ =>
        (discoverDigestWordsEq P cert s fid).map FrontendBindingCand.digestWordsEq

/-- Executable gate checking all bound intrinsics of a linked frontend program. -/
def checkFrontendLinked (l : Driver.TypedLinked) : Bool :=
  let P := StructuredEntry.functionsOnly l.firWork
  checkFrontendBindings P l.lowered.cert l.bigNatPlan
    l.prepared.environment.source l.boundFunIds (discoverFrontendBindings l)

end IxCC.AiurBackend.FrontendBindings
