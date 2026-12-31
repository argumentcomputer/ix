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

/-! ## Section 4: Pure Protocol `v7` / `B2M16` Polymorphic Frontend Binding Checker & Discovery

Extends frontend intrinsic checking to the live Pure Protocol `v7` / `B2M16` bindings
(`b2m16.compress64`, `ixvm.bytes.pack16_mod`, `ixvm.bytes.digest_words_eq`) while rejecting
retired `blake3.*` bindings fail-closed. Legacy `FrontendBindingCand` / `discoverFrontendBindings`
/ `checkFrontendLinked` above remain intact for backward-compatible v6 tests and proofs. -/

/-- Candidate certificate for a `b2m16.compress64` (`BytesPrim::b2m16_compress64`, arity 9)
binding at arbitrary `fid`. -/
structure B2M16Compress64Cand where
  fid : FunId
  hlNm : String
  hhNm : String
  m0Nm : String
  m1Nm : String
  m2Nm : String
  m3Nm : String
  tlNm : String
  thNm : String
  ilNm : String
  dHL : Nat
  cHL : CtorInfo
  idxHL : Nat
  bHL : Nat
  dHH : Nat
  cHH : CtorInfo
  idxHH : Nat
  bHH : Nat
  dM0 : Nat
  cM0 : CtorInfo
  idxM0 : Nat
  bM0 : Nat
  dM1 : Nat
  cM1 : CtorInfo
  idxM1 : Nat
  bM1 : Nat
  dM2 : Nat
  cM2 : CtorInfo
  idxM2 : Nat
  bM2 : Nat
  dM3 : Nat
  cM3 : CtorInfo
  idxM3 : Nat
  bM3 : Nat
  bTL : Nat
  bTH : Nat
  bIL : Nat
  dOut : Nat
  cOut : CtorInfo
  idxOut : Nat
  dLo : Nat
  cLo : CtorInfo
  idxLo : Nat
  bLo : Nat
  dHi : Nat
  cHi : CtorInfo
  idxHi : Nat
  bHi : Nat

/-- Parameter names of a `B2M16Compress64Cand` in canonical 9-argument order. -/
def B2M16Compress64Cand.paramNames (c : B2M16Compress64Cand) : List String :=
  [c.hlNm, c.hhNm, c.m0Nm, c.m1Nm, c.m2Nm, c.m3Nm, c.tlNm, c.thNm, c.ilNm]

/-- Data-type IDs closed under `BigSlotBridge` for a `B2M16Compress64Cand`. -/
def B2M16Compress64Cand.dataIds (c : B2M16Compress64Cand) : List Nat :=
  [c.dHL, c.dHH, c.dM0, c.dM1, c.dM2, c.dM3, c.dOut, c.dLo, c.dHi]

/-- Candidate certificate for an `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`, arity 16)
binding at arbitrary `fid`. -/
structure Pack16ModCand where
  fid : FunId
  pNames : List String
  rIns : List TypedRep.Rep
  dOut : Nat
  cOut : CtorInfo
  idxOut : Nat
  bound : Nat

/-- Tagged union of live Pure Protocol `v7` / `B2M16` frontend intrinsic binding candidates
(zero retired `blake3.*` variants). -/
inductive FrontendBindingB2M16Cand where
  | digestWordsEq (c : DigestWordsEqCand)
  | b2m16Compress64 (c : B2M16Compress64Cand)
  | pack16Mod (c : Pack16ModCand)

/-- Target `FunId` covered by a `FrontendBindingB2M16Cand`. -/
def FrontendBindingB2M16Cand.fid : FrontendBindingB2M16Cand → FunId
  | .digestWordsEq c => c.fid
  | .b2m16Compress64 c => c.fid
  | .pack16Mod c => c.fid

/-- Expected prepared Aiur body of a `b2m16.compress64` wrapper matching
`BytesPrimLink.bytesPrimOpBody .b2m16Compress64` and
`CodecBytesBoundRel8.bytesPrim_b2m16_compress64_bigBoundSoundRelative`. -/
def b2m16Compress64Body (F : Type) [Field F] (P : Program) (cert : ShapeCert)
    (c : B2M16Compress64Cand) : Aiur.Generic.Expr F :=
  let feat := TypedRep.scanFeatures P
  CodecBytesBoundSound.unpackDigestWordsBody c.dHL (Lower.ctorNameOf c.idxHL c.cHL.key)
    (TypedRep.dataIsPtr P cert feat c.dHL) "hl" (.var c.hlNm) fun ehl =>
  CodecBytesBoundSound.unpackDigestWordsBody c.dHH (Lower.ctorNameOf c.idxHH c.cHH.key)
    (TypedRep.dataIsPtr P cert feat c.dHH) "hh" (.var c.hhNm) fun ehh =>
  CodecBytesBoundSound.unpackDigestWordsBody c.dM0 (Lower.ctorNameOf c.idxM0 c.cM0.key)
    (TypedRep.dataIsPtr P cert feat c.dM0) "m0" (.var c.m0Nm) fun em0 =>
  CodecBytesBoundSound.unpackDigestWordsBody c.dM1 (Lower.ctorNameOf c.idxM1 c.cM1.key)
    (TypedRep.dataIsPtr P cert feat c.dM1) "m1" (.var c.m1Nm) fun em1 =>
  CodecBytesBoundSound.unpackDigestWordsBody c.dM2 (Lower.ctorNameOf c.idxM2 c.cM2.key)
    (TypedRep.dataIsPtr P cert feat c.dM2) "m2" (.var c.m2Nm) fun em2 =>
  CodecBytesBoundSound.unpackDigestWordsBody c.dM3 (Lower.ctorNameOf c.idxM3 c.cM3.key)
    (TypedRep.dataIsPtr P cert feat c.dM3) "m3" (.var c.m3Nm) fun em3 =>
  CodecBytesBoundSound.packAddr64Body c.dOut (Lower.ctorNameOf c.idxOut c.cOut.key)
    (TypedRep.dataIsPtr P cert feat c.dOut)
    c.dLo (Lower.ctorNameOf c.idxLo c.cLo.key) (TypedRep.dataIsPtr P cert feat c.dLo)
    c.dHi (Lower.ctorNameOf c.idxHi c.cHi.key) (TypedRep.dataIsPtr P cert feat c.dHi)
    (.call "BytesPrim::b2m16_compress64" (some [])
      [ehl, ehh, em0, em1, em2, em3, .var c.tlNm, .var c.thNm, .var c.ilNm])

/-- Expected prepared Aiur body of an `ixvm.bytes.pack16_mod` wrapper matching
`BytesPrimLink.bytesPrimOpBody .pack16Mod` and
`CodecBytesBoundRel8.bytesPrim_pack_16bytes_mod_bigBoundSoundRelative`. -/
def pack16ModBody (F : Type) [Field F] (P : Program) (cert : ShapeCert)
    (c : Pack16ModCand) : Aiur.Generic.Expr F :=
  CodecBytesBoundSound.wrapQuadBody c.dOut (Lower.ctorNameOf c.idxOut c.cOut.key)
    (TypedRep.dataIsPtr P cert (TypedRep.scanFeatures P) c.dOut)
    (.call "BytesPrim::pack_16bytes_mod" (some []) (c.pNames.map .var))

/-- Polymorphic check for a 1-constructor 2-field `Addr64Layout` (`lo, hi : DigestWords`,
inline fields, boxed or unboxed). -/
def checkAddr64Out (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idxOut : Nat)
    (dLo : Nat) (cLo : CtorInfo) (idxLo bLo : Nat)
    (dHi : Nat) (cHi : CtorInfo) (idxHi bHi : Nat) : Bool :=
  match cert.data? dOut, P.ctors[idxOut]? with
  | some D, some eOut =>
    match D.ctors with
    | [(key, [shLo, shHi])] =>
      let feat := TypedRep.scanFeatures P
      decide (key = cOut.key ∧ eOut.key = key ∧ eOut.arity = 2) &&
      TypedRep.repOf P cert feat shLo == .data dLo &&
      TypedRep.repOf P cert feat shHi == .data dHi &&
      !TypedRep.dataFieldNeedsPtr P cert feat dOut (.data dLo) &&
      !TypedRep.dataFieldNeedsPtr P cert feat dOut (.data dHi) &&
      checkDigestIn P cert dLo cLo idxLo bLo &&
      checkDigestIn P cert dHi cHi idxHi bHi
    | _ => false
  | _, _ => false

/-- Polymorphic check for a 1-constructor 4-`UInt32` `QuadU32Layout` (`4294967296 ≤ bound`). -/
def checkQuadU32 (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idxOut bound : Nat) : Bool :=
  match cert.data? dOut, P.ctors[idxOut]? with
  | some D, some eOut =>
    match D.ctors with
    | [(key, fl)] =>
      decide (key = cOut.key ∧ eOut.key = key ∧ eOut.arity = 4 ∧ fl.length = 4 ∧
        4294967296 ≤ bound) &&
      fl.all fun sh => TypedRep.repOf P cert (TypedRep.scanFeatures P) sh == .nat bound
    | _ => false
  | _, _ => false

/-- Byte-or-`Nat` input representation predicate for `ixvm.bytes.pack16_mod`. -/
def isByteOrNatRep : TypedRep.Rep → Bool
  | .w8 => true
  | .nat _ => true
  | _ => false

/-- Complete executable check for a `b2m16.compress64` binding directly in `s.world`. -/
def checkB2M16Compress64Binding {F : Type} [Field F] [DecidableEq F]
    (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Aiur.Generic.Source F) (c : B2M16Compress64Cand) : Bool :=
  match P.fun? c.fid with
  | none => false
  | some fd =>
    let pNames := c.paramNames
    BytesPrimSpec.checkBytesPrimWorld s &&
    checkDigestIn P cert c.dHL c.cHL c.idxHL c.bHL &&
    checkDigestIn P cert c.dHH c.cHH c.idxHH c.bHH &&
    checkDigestIn P cert c.dM0 c.cM0 c.idxM0 c.bM0 &&
    checkDigestIn P cert c.dM1 c.cM1 c.idxM1 c.bM1 &&
    checkDigestIn P cert c.dM2 c.cM2 c.idxM2 c.bM2 &&
    checkDigestIn P cert c.dM3 c.cM3 c.idxM3 c.bM3 &&
    checkAddr64Out P cert c.dOut c.cOut c.idxOut
      c.dLo c.cLo c.idxLo c.bLo c.dHi c.cHi c.idxHi c.bHi &&
    Lower.allDistinct pNames &&
    pNames.all (fun x =>
      ["hl", "hh", "m0", "m1", "m2", "m3"].all fun pfx =>
        !((List.range 8).map fun i => s!"_bp_{pfx}_{i}").contains x) &&
    StreamBindings.checkBigSlotBridge P cert plan c.dataIds c.fid &&
    BoundLink.funParamReps P cert c.fid fd ==
      [.data c.dHL, .data c.dHH, .data c.dM0, .data c.dM1, .data c.dM2, .data c.dM3,
       .nat c.bTL, .nat c.bTH, .nat c.bIL] &&
    BoundLink.funRetRep P cert c.fid == .data c.dOut &&
    fd.params.map Prod.fst == List.range 9 &&
    checkSourceFn s (Lower.qualified (Lower.funName c.fid)) pNames
      (b2m16Compress64Body F P cert c)

/-- Complete executable check for an `ixvm.bytes.pack16_mod` binding directly in `s.world`. -/
def checkPack16ModBinding {F : Type} [Field F] [DecidableEq F]
    (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Aiur.Generic.Source F) (c : Pack16ModCand) : Bool :=
  match P.fun? c.fid with
  | none => false
  | some fd =>
    BytesPrimSpec.checkBytesPrimWorld s &&
    checkQuadU32 P cert c.dOut c.cOut c.idxOut c.bound &&
    c.pNames.length == 16 &&
    Lower.allDistinct c.pNames &&
    c.rIns.length == 16 &&
    c.rIns.all isByteOrNatRep &&
    StreamBindings.checkBigSlotBridge P cert plan [c.dOut] c.fid &&
    BoundLink.funParamReps P cert c.fid fd == c.rIns &&
    BoundLink.funRetRep P cert c.fid == .data c.dOut &&
    fd.params.map Prod.fst == List.range 16 &&
    checkSourceFn s (Lower.qualified (Lower.funName c.fid)) c.pNames
      (pack16ModBody F P cert c)

/-- Dispatch a single `FrontendBindingB2M16Cand` to its executable checker. -/
def checkFrontendBindingB2M16 {F : Type} [Field F] [DecidableEq F]
    (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Aiur.Generic.Source F) : FrontendBindingB2M16Cand → Bool
  | .digestWordsEq c => checkDigestWordsEqBinding P cert plan s c
  | .b2m16Compress64 c => checkB2M16Compress64Binding P cert plan s c
  | .pack16Mod c => checkPack16ModBinding P cert plan s c

/-- Verify that every `f ∈ boundFids` is covered by a live `B2M16` candidate in `cands` and
every candidate passes its binding check against `(P, cert, plan, s)`. -/
def checkFrontendBindingsB2M16 {F : Type} [Field F] [DecidableEq F]
    (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Aiur.Generic.Source F) (boundFids : List FunId)
    (cands : List FrontendBindingB2M16Cand) : Bool :=
  boundFids.all (fun f => cands.any fun c => c.fid == f) &&
  cands.all (checkFrontendBindingB2M16 P cert plan s)

/-- Helper: discover `(CtorInfo, idx, bound)` for a 1-ctor 8-word `DigestWords` data ID `d`. -/
private def discoverDigestIn (P : Program) (cert : ShapeCert) (d : Nat) :
    Option (CtorInfo × Nat × Nat) :=
  match cert.data? d with
  | some D =>
    match D.ctors with
    | [(key, sh0 :: _)] =>
      match P.ctorInfo? key, TypedRep.repOf P cert (TypedRep.scanFeatures P) sh0 with
      | some c, .nat bound =>
        let idx := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == key
        some (c, idx, bound)
      | _, _ => none
    | _ => none
  | none => none

/-- Untrusted structural discovery of a `b2m16.compress64` binding candidate from the linked
FIR program, shape certificate, and prepared Aiur source. -/
def discoverB2M16Compress64 {F : Type} [DecidableEq F] (P : Program) (cert : ShapeCert)
    (s : Aiur.Generic.Source F) (fid : FunId) : Option B2M16Compress64Cand :=
  match s.program.findFunction? (Lower.qualified (Lower.funName fid)), P.fun? fid with
  | some fnSrc, some fd =>
    match fnSrc.params with
    | [(hlNm, _), (hhNm, _), (m0Nm, _), (m1Nm, _), (m2Nm, _), (m3Nm, _),
       (tlNm, _), (thNm, _), (ilNm, _)] =>
      match BoundLink.funParamReps P cert fid fd, BoundLink.funRetRep P cert fid with
      | [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3,
         .nat bTL, .nat bTH, .nat bIL], .data dOut =>
        match discoverDigestIn P cert dHL, discoverDigestIn P cert dHH,
              discoverDigestIn P cert dM0, discoverDigestIn P cert dM1,
              discoverDigestIn P cert dM2, discoverDigestIn P cert dM3,
              cert.data? dOut with
        | some (cHL, idxHL, bHL), some (cHH, idxHH, bHH),
          some (cM0, idxM0, bM0), some (cM1, idxM1, bM1),
          some (cM2, idxM2, bM2), some (cM3, idxM3, bM3),
          some DOut =>
          match DOut.ctors with
          | [(keyOut, [shLo, shHi])] =>
            let feat := TypedRep.scanFeatures P
            match P.ctorInfo? keyOut,
                  TypedRep.repOf P cert feat shLo, TypedRep.repOf P cert feat shHi with
            | some cOut, .data dLo, .data dHi =>
              match discoverDigestIn P cert dLo, discoverDigestIn P cert dHi with
              | some (cLo, idxLo, bLo), some (cHi, idxHi, bHi) =>
                let idxOut := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == keyOut
                some {
                  fid, hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm,
                  dHL, cHL, idxHL, bHL, dHH, cHH, idxHH, bHH,
                  dM0, cM0, idxM0, bM0, dM1, cM1, idxM1, bM1,
                  dM2, cM2, idxM2, bM2, dM3, cM3, idxM3, bM3,
                  bTL, bTH, bIL,
                  dOut, cOut, idxOut, dLo, cLo, idxLo, bLo, dHi, cHi, idxHi, bHi
                }
              | _, _ => none
            | _, _, _ => none
          | _ => none
        | _, _, _, _, _, _, _ => none
      | _, _ => none
    | _ => none
  | _, _ => none

/-- Untrusted structural discovery of an `ixvm.bytes.pack16_mod` binding candidate from the
linked FIR program, shape certificate, and prepared Aiur source. -/
def discoverPack16Mod {F : Type} [DecidableEq F] (P : Program) (cert : ShapeCert)
    (s : Aiur.Generic.Source F) (fid : FunId) : Option Pack16ModCand :=
  match s.program.findFunction? (Lower.qualified (Lower.funName fid)), P.fun? fid with
  | some fnSrc, some fd =>
    let pNames := fnSrc.params.map Prod.fst
    let rIns := BoundLink.funParamReps P cert fid fd
    if pNames.length != 16 || rIns.length != 16 then none
    else
      match BoundLink.funRetRep P cert fid with
      | .data dOut =>
        match cert.data? dOut with
        | some DOut =>
          match DOut.ctors with
          | [(keyOut, sh0 :: _)] =>
            match P.ctorInfo? keyOut, TypedRep.repOf P cert (TypedRep.scanFeatures P) sh0 with
            | some cOut, .nat bound =>
              let idxOut := P.ctors.findIdx fun (e : IxCC.Lam.CtorInfo) => e.key == keyOut
              some { fid, pNames, rIns, dOut, cOut, idxOut, bound }
            | _, _ => none
          | _ => none
        | none => none
      | _ => none
  | _, _ => none

/-- True iff `l.linkedBindings` contains zero retired `blake3.*` intrinsics. -/
def noRetiredBlake3Bindings (l : Driver.TypedLinked) : Bool :=
  l.linkedBindings.all fun b => !b.2.1.startsWith "blake3."

/-- Untrusted discovery of live Pure Protocol `v7` / `B2M16` frontend intrinsic binding
candidates for `l` (`b2m16.compress64`, `ixvm.bytes.pack16_mod`, `ixvm.bytes.digest_words_eq`;
rejects retired `blake3.*`). -/
def discoverFrontendBindingsB2M16 (l : Driver.TypedLinked) : List FrontendBindingB2M16Cand :=
  let P := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let s := l.prepared.environment.source
  l.boundFunIds.filterMap fun fid =>
    match l.linkedBindings.find? (fun b => b.1 == Lower.funName fid) with
    | some (_, "b2m16.compress64", _) =>
      (discoverB2M16Compress64 P cert s fid).map FrontendBindingB2M16Cand.b2m16Compress64
    | some (_, "ixvm.bytes.pack16_mod", _) =>
      (discoverPack16Mod P cert s fid).map FrontendBindingB2M16Cand.pack16Mod
    | some (_, "ixvm.bytes.digest_words_eq", _) =>
      (discoverDigestWordsEq P cert s fid).map FrontendBindingB2M16Cand.digestWordsEq
    | some (_, _, _) => none
    | none =>
      ((discoverB2M16Compress64 P cert s fid).map FrontendBindingB2M16Cand.b2m16Compress64).orElse
        fun _ =>
          ((discoverPack16Mod P cert s fid).map FrontendBindingB2M16Cand.pack16Mod).orElse fun _ =>
            (discoverDigestWordsEq P cert s fid).map FrontendBindingB2M16Cand.digestWordsEq

/-- Executable Pure Protocol `v7` / `B2M16` gate checking all bound intrinsics of a linked
frontend program (`b2m16.compress64`, `ixvm.bytes.pack16_mod`, `ixvm.bytes.digest_words_eq`,
zero retired `blake3.*`). -/
def checkFrontendLinkedB2M16 (l : Driver.TypedLinked) : Bool :=
  let P := StructuredEntry.functionsOnly l.firWork
  noRetiredBlake3Bindings l &&
  checkFrontendBindingsB2M16 P l.lowered.cert l.bigNatPlan
    l.prepared.environment.source l.boundFunIds (discoverFrontendBindingsB2M16 l)

end IxCC.AiurBackend.FrontendBindings
