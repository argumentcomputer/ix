import Ix.Ixon
import Ix.KernelCheck.Step
import Ix.KernelCheck.Stream
import IxCK.Kernel.Inductives.StructParts
import IxCK.Experimental.X86.Wire

/-!
# Streaming `.ixe` → Chunked `IXKC` Exporter (`tools/ixck-x86/DumpIxk1.lean`)

Streams a real `.ixe` artifact (up to full `InitStd.ixe` / `Mathlib.ixe`, `689K+`
records) via `Benchmarks.Kernel.CheckIxeStream.load`, lowers every accepted
record into dense-indexed, DAG-shared `IXK1` chunks (`<= 2 MiB` / `<= 256` decls
per chunk), and writes an `IXKC` container directly to disk without holding the
whole output in RAM.

Usage:
  dump_ixk1 <input.ixe> <out.ixkc> <max_records_or_0_for_all> [--oracle] [--cidmap <path>]
-/

open Ix.Kernel Ix.Kernel.Reader Benchmarks.Kernel.CheckIxeStep Benchmarks.Kernel.CheckIxeStream
open Ix.Experimental.X86

private def ixkcMagic : UInt32 := 0x434B5849 -- "IXKC"

private def roleToCid? : Role → Option ConstId
  | .nat           => some cidNat
  | .natZero       => some cidNatZero
  | .natSucc       => some cidNatSucc
  | .natRec        => some cidNatRec
  | .bool          => some cidBool
  | .boolFalse     => some cidBoolFalse
  | .boolTrue      => some cidBoolTrue
  | .boolRec       => some cidBoolRec
  | .eq            => some cidEq
  | .eqRefl        => some cidEqRefl
  | .eqRec         => some cidEqRec
  | .punit         => some cidPUnit
  | .punitUnit     => some cidPUnitUnit
  | .punitRec      => some cidPUnitRec
  | .empty         => some cidEmpty
  | .emptyRec      => some cidEmptyRec
  | .false         => some cidFalse
  | .falseRec      => some cidFalseRec
  | .quot          => some cidQuot
  | .quotMk        => some cidQuotMk
  | .quotLift      => some cidQuotLift
  | .quotInd       => some cidQuotInd
  | .quotSound     => some cidQuotSound
  | .natPred       => some cidNatPred
  | .natAdd        => some cidNatAdd
  | .natSub        => some cidNatSub
  | .natMul        => some cidNatMul
  | .natPow        => some cidNatPow
  | .natBeq        => some cidNatBeq
  | .natBle        => some cidNatBle
  | .natDiv        => some cidNatDiv
  | .natMod        => some cidNatMod
  | .natGcd        => some cidNatGcd
  | .natLand       => some cidNatLand
  | .natLor        => some cidNatLor
  | .natXor        => some cidNatXor
  | .natShiftLeft  => some cidNatShiftLeft
  | .natShiftRight => some cidNatShiftRight
  | .string        => some cidString
  | .stringOfList  => some cidStringOfList
  | .list          => some cidList
  | .listNil       => some cidListNil
  | .listCons      => some cidListCons
  | .char          => some cidChar
  | .charOfNat     => some cidCharOfNat
  | .and           => some cidAnd
  | .andIntro      => some cidAndIntro
  | .andRec        => some cidAndRec
  | .propext       => some cidPropext
  | .choice        => some cidChoice
  | _              => none

private structure DeclEnc where
  lvlNodes  : Array (UInt8 × UInt32 × UInt32) := #[]
  lvlMap    : Std.HashMap Level UInt32 := {}
  exprBytes : Array UInt8 := #[]
  exprCount : Nat := 0
  exprMap   : Std.HashMap (Expr .anon) UInt32 := {}

private def lpIndex (lps : List LevelParam) (p : LevelParam) : UInt32 :=
  match lps.idxOf? p with
  | some i => UInt32.ofNat i
  | none => UInt32.ofNat p

private partial def encLevel (lps : List LevelParam) (l : Level) (st : DeclEnc) :
    UInt32 × DeclEnc :=
  match st.lvlMap[l]? with
  | some idx => (idx, st)
  | none =>
    let (node, st1) := match l with
      | .zero => ((ltagZero, (0 : UInt32), (0 : UInt32)), st)
      | .succ u =>
        let (iu, s1) := encLevel lps u st
        ((ltagSucc, iu, (0 : UInt32)), s1)
      | .max u v =>
        let (iu, s1) := encLevel lps u st
        let (iv, s2) := encLevel lps v s1
        ((ltagMax, iu, iv), s2)
      | .imax u v =>
        let (iu, s1) := encLevel lps u st
        let (iv, s2) := encLevel lps v s1
        ((ltagIMax, iu, iv), s2)
      | .param p => ((ltagParam, lpIndex lps p, (0 : UInt32)), st)
    let idx := UInt32.ofNat st1.lvlNodes.size
    let st2 := { st1 with lvlNodes := st1.lvlNodes.push node, lvlMap := st1.lvlMap.insert l idx }
    (idx, st2)

private partial def encExpr (lps : List LevelParam) (cidOf : Key .anon → Option ConstId)
    (e : Expr .anon) (st : DeclEnc) : Option (UInt32 × DeclEnc) := do
  match st.exprMap[e]? with
  | some idx => pure (idx, st)
  | none =>
    let (bytes', st1) ← match e with
      | .bvar i =>
        pure (pushU32 (pushU8 st.exprBytes etagBVar) (UInt32.ofNat i), st)
      | .fvar _ _ => none
      | .sort u =>
        let (iu, s1) := encLevel lps u st
        pure (pushU32 (pushU8 s1.exprBytes etagSort) iu, s1)
      | .const k us =>
        let cid ← cidOf k
        let mut s := st
        let mut idxs : Array UInt32 := Array.emptyWithCapacity us.length
        for u in us do
          let (iu, s') := encLevel lps u s
          s := s'
          idxs := idxs.push iu
        let mut bs := pushU8 (pushU32 (pushU8 s.exprBytes etagConst) cid) (UInt8.ofNat idxs.size)
        for iu in idxs do bs := pushU32 bs iu
        pure (bs, s)
      | .app f a =>
        let (fi, s1) ← encExpr lps cidOf f st
        let (ai, s2) ← encExpr lps cidOf a s1
        pure (pushU32 (pushU32 (pushU8 s2.exprBytes etagApp) fi) ai, s2)
      | .lam ty b _ =>
        let (ti, s1) ← encExpr lps cidOf ty st
        let (bi, s2) ← encExpr lps cidOf b s1
        pure (pushU16 (pushU32 (pushU32 (pushU8 s2.exprBytes etagLam) ti) bi) 0, s2)
      | .forallE ty b _ =>
        let (ti, s1) ← encExpr lps cidOf ty st
        let (bi, s2) ← encExpr lps cidOf b s1
        pure (pushU16 (pushU32 (pushU32 (pushU8 s2.exprBytes etagForallE) ti) bi) 0, s2)
      | .letE ty v b _ =>
        let (ti, s1) ← encExpr lps cidOf ty st
        let (vi, s2) ← encExpr lps cidOf v s1
        let (bi, s3) ← encExpr lps cidOf b s2
        pure (pushU32 (pushU32 (pushU32 (pushU8 s3.exprBytes etagLetE) ti) vi) bi, s3)
      | .lit (.natVal n) =>
        pure (pushBigNat (pushU8 st.exprBytes etagNatLit) n, st)
      | .lit (.strVal s) =>
        let utf8 := s.toUTF8
        let mut bs := pushU32 (pushU8 st.exprBytes etagStrLit) (UInt32.ofNat utf8.size)
        for i in [0:utf8.size] do
          bs := bs.push (utf8.get! i)
        pure (bs, st)
      | .proj sn fidx sub =>
        let scid ← cidOf sn
        let (si, s1) ← encExpr lps cidOf sub st
        pure (pushU32 (pushU32 (pushU32 (pushU8 s1.exprBytes etagProj) scid) (UInt32.ofNat fidx)) si, s1)
    let idx := UInt32.ofNat st1.exprCount
    let st2 := { st1 with
      exprBytes := bytes'
      exprCount := st1.exprCount + 1
      exprMap := st1.exprMap.insert e idx }
    pure (idx, st2)

private structure CtorMeta where
  parentInd : Key .anon
  numParams : Nat
  numFields : Nat

private structure IndMeta where
  numParams  : Nat
  numFields  : Nat
  isK        : Bool
  isEta      : Bool
  isUnitLike : Bool
  etaCtor    : Option (Key .anon)
  resSort    : Level
  proj       : Option (Key .anon × Nat × Nat × Level × Array (Expr .anon))

private def countPis : Expr .anon → Nat
  | .forallE _ b _ => 1 + countPis b
  | _ => 0

private def resSortOf (ty : Expr .anon) : Level :=
  match ty.piResult with
  | .sort u => u
  | _ => .zero

private def ctorParentKey (ty : Expr .anon) : Option (Key .anon) :=
  match ty.piResult.getAppFn with
  | .const k _ => some k
  | _ => none

private def encodeRecord (cidOf : Key .anon → Option ConstId)
    (ctorMeta : Std.HashMap (Key .anon) CtorMeta)
    (indMeta : Std.HashMap (Key .anon) IndMeta)
    (kind : UInt8) (cv : ConstantVal .anon)
    (val? : Option (Expr .anon))
    (hint : ReducibilityHint)
    (nParams nFields rPref : Nat)
    (rules : List (RecRule .anon)) : Option (Array UInt8) := do
  let cid ← cidOf cv.name
  let lps := cv.levelParams
  let mut enc : DeclEnc := {}
  let (tyIdx, enc1) ← encExpr lps cidOf cv.type enc
  enc := enc1
  let valIdx ← match val? with
    | none => pure (0 : UInt32)
    | some v =>
      let (vi, e2) ← encExpr lps cidOf v enc
      enc := e2
      pure vi
  let (hKind, hHeight) := match hint with
    | .opaque => (hintOpaque, (0 : UInt32))
    | .abbrev => (hintAbbrev, (0 : UInt32))
    | .regular h => (hintRegular, UInt32.ofNat h)
  let mut encRules : Array (ConstId × UInt32 × UInt32 × UInt32 × UInt8) := #[]
  let mut recIsK := false
  for rl in rules do
    let ccid ← cidOf rl.ctor
    let (ri, e2) ← encExpr lps cidOf rl.rhs enc
    enc := e2
    let (cp, rk, re) := match ctorMeta[rl.ctor]? with
      | some cm =>
        let (kB, eB) := match indMeta[cm.parentInd]? with
          | some im =>
            let isSingle := rules.length == 1
            (isSingle && im.isK && rl.nfields == 0,
             isSingle && im.isEta && im.etaCtor == some rl.ctor)
          | none => (rl.k, rl.eta)
        (cm.numParams, kB || rl.k, eB || rl.eta)
      | none => (rl.ctorParams, rl.k, rl.eta)
    if rk then recIsK := true
    let rFlags : UInt8 := (if rk then 1 else 0) ||| (if re then 2 else 0)
    encRules := encRules.push (ccid, UInt32.ofNat cp, UInt32.ofNat rl.nfields, ri, rFlags)

  let (isK, isEta, isUnitLike, optProj, optExtra, effNP, effNF) ←
    if kind == ckindInd then
      match indMeta[cv.name]? with
      | none => pure (false, false, false, none, none, nParams, nFields)
      | some im =>
        let (rsIdx, e2) := encLevel lps im.resSort enc
        enc := e2
        let optP ← match im.proj with
          | none => pure none
          | some (ctorK, np, nf, sSort, bodies) =>
            let ccid ← cidOf ctorK
            let (ssIdx, e3) := encLevel lps sSort enc
            enc := e3
            let mut fidxs : Array UInt32 := Array.emptyWithCapacity bodies.size
            for body in bodies do
              let (bi, e4) ← encExpr lps cidOf body enc
              enc := e4
              fidxs := fidxs.push bi
            pure (some (cid, ccid, UInt32.ofNat np, UInt32.ofNat nf, ssIdx, fidxs))
        let auxCid ← match im.etaCtor with
          | some ck => cidOf ck
          | none => pure (0 : ConstId)
        pure (im.isK, im.isEta, im.isUnitLike, optP, some (auxCid, rsIdx), im.numParams, im.numFields)
    else if kind == ckindCtor then
      let extra ← match ctorMeta[cv.name]? with
        | some cm =>
          match cidOf cm.parentInd with
          | some pcid => pure (some (pcid, (0 : UInt32)))
          | none => pure none
        | none => pure none
      pure (false, false, false, none, extra, nParams, nFields)
    else
      pure (recIsK, false, false, none, none, nParams, nFields)

  let flags : UInt8 :=
    (if isK then 1 else 0) |||
    (if optProj.isSome then 2 else 0) |||
    (if isEta then 4 else 0) |||
    (if isUnitLike then 8 else 0) |||
    (if optExtra.isSome then 16 else 0)

  let mut b : Array UInt8 := Array.emptyWithCapacity (80 + enc.lvlNodes.size * 9 + enc.exprBytes.size)
  b := pushU8 b kind
  b := pushU32 b cid
  b := pushU32 b (UInt32.ofNat lps.length)
  b := pushU8 b hKind
  b := pushU32 b hHeight
  b := pushU32 b (UInt32.ofNat effNP)
  b := pushU32 b (UInt32.ofNat effNF)
  b := pushU32 b (UInt32.ofNat rPref)
  b := pushU8 b flags
  b := pushU32 b (UInt32.ofNat enc.lvlNodes.size)
  for (tag, a0, a1) in enc.lvlNodes do
    b := pushU32 (pushU32 (pushU8 b tag) a0) a1
  b := pushU32 b (UInt32.ofNat enc.exprCount)
  b := b ++ enc.exprBytes
  b := pushU32 b tyIdx
  b := pushU32 b valIdx
  b := pushU32 b (UInt32.ofNat encRules.size)
  for (ccid, cp, nf, ri, rf) in encRules do
    b := pushU8 (pushU32 (pushU32 (pushU32 (pushU32 b ccid) cp) nf) ri) rf
  match optProj with
  | none => pure ()
  | some (scid, ccid, np, nf, ssIdx, fidxs) =>
    b := pushU32 (pushU32 (pushU32 (pushU32 (pushU32 b scid) ccid) np) nf) ssIdx
    for fi in fidxs do b := pushU32 b fi
  match optExtra with
  | none => pure ()
  | some (auxCid, rsIdx) =>
    b := pushU32 (pushU32 b auxCid) rsIdx
  pure b

private def wrapIxk1Chunk (recs : Array (Array UInt8)) : Array UInt8 := Id.run do
  let mut total := 8
  for r in recs do total := total + r.size
  let mut b := Array.emptyWithCapacity total
  b := pushU32 b ixk1Magic
  b := pushU32 b (UInt32.ofNat recs.size)
  for r in recs do b := b ++ r
  b

private structure StreamStateOut where
  handle      : IO.FS.Handle
  cidHandle?  : Option IO.FS.Handle
  keyToCid    : Std.HashMap (Key .anon) ConstId := {}
  ctorMeta    : Std.HashMap (Key .anon) CtorMeta := {}
  indMeta     : Std.HashMap (Key .anon) IndMeta := {}
  nextUser    : UInt32 := cidFirstUser
  curRecs     : Array (Array UInt8) := #[]
  curBytes    : Nat := 8
  numChunks   : Nat := 0
  totalBytes  : Nat := 8
  emitted     : Nat := 0
  unencodable : Nat := 0
  maxLps      : Nat := 0
  maxRecBytes : Nat := 0

private def allocCid (st : StreamStateOut) (k : Key .anon) : ConstId × StreamStateOut :=
  match st.keyToCid[k]? with
  | some cid => (cid, st)
  | none =>
    let cid := match k with
      | .role r => (roleToCid? r).getD st.nextUser
      | _ => st.nextUser
    let nextU := if cid == st.nextUser then st.nextUser + 1 else st.nextUser
    (cid, { st with keyToCid := st.keyToCid.insert k cid, nextUser := nextU })

private def flushChunk (st : StreamStateOut) : IO StreamStateOut := do
  if st.curRecs.isEmpty then return st
  let ch := wrapIxk1Chunk st.curRecs
  let lenBuf := pushU32 (Array.emptyWithCapacity 4) (UInt32.ofNat ch.size)
  st.handle.write (ByteArray.mk lenBuf)
  st.handle.write (ByteArray.mk ch)
  return { st with
    curRecs := #[]
    curBytes := 8
    numChunks := st.numChunks + 1
    totalBytes := st.totalBytes + 4 + ch.size }

private def pushRec (st : StreamStateOut) (k : Key .anon) (kind : UInt8)
    (recBytes : Array UInt8) : IO StreamStateOut := do
  let mut st := st
  if st.curRecs.size >= 256 || st.curBytes + recBytes.size > (2 <<< 20) then
    st ← flushChunk st
  if let some ch := st.cidHandle? then
    let cid := st.keyToCid[k]?.getD 0
    ch.putStrLn s!"{cid}\t{kind}\t{k}"
  let maxRB := Nat.max st.maxRecBytes recBytes.size
  return { st with
    curRecs := st.curRecs.push recBytes
    curBytes := st.curBytes + recBytes.size
    emitted := st.emitted + 1
    maxRecBytes := maxRB }

private def emitDecl (st : StreamStateOut) (d : Declaration .anon) : IO StreamStateOut := do
  match d with
  | .basisDecl _ => return st
  | .axiomDecl cv =>
    if cv.name == sorryAxName || cv.name.isCompilerTrust then
      return st
    let (_, st1) := allocCid st cv.name
    let cidOf := fun k => st1.keyToCid[k]?
    match encodeRecord cidOf st1.ctorMeta st1.indMeta ckindAxiom cv none .opaque 0 0 0 [] with
    | none => return { st with unencodable := st.unencodable + 1 }
    | some rb =>
      let st2 := { st1 with maxLps := Nat.max st1.maxLps cv.levelParams.length }
      pushRec st2 cv.name ckindAxiom rb
  | .quotDecl _ cv =>
    let (_, st1) := allocCid st cv.name
    let cidOf := fun k => st1.keyToCid[k]?
    match encodeRecord cidOf st1.ctorMeta st1.indMeta ckindAxiom cv none .opaque 0 0 0 [] with
    | none => return { st with unencodable := st.unencodable + 1 }
    | some rb =>
      let st2 := { st1 with maxLps := Nat.max st1.maxLps cv.levelParams.length }
      pushRec st2 cv.name ckindAxiom rb
  | .defnDecl cv val hint =>
    let (_, st1) := allocCid st cv.name
    let cidOf := fun k => st1.keyToCid[k]?
    match encodeRecord cidOf st1.ctorMeta st1.indMeta ckindDefn cv (some val) hint 0 0 0 [] with
    | none => return { st with unencodable := st.unencodable + 1 }
    | some rb =>
      let st2 := { st1 with maxLps := Nat.max st1.maxLps cv.levelParams.length }
      pushRec st2 cv.name ckindDefn rb
  | .thmDecl cv val =>
    let (_, st1) := allocCid st cv.name
    let cidOf := fun k => st1.keyToCid[k]?
    match encodeRecord cidOf st1.ctorMeta st1.indMeta ckindThm cv (some val) .opaque 0 0 0 [] with
    | none => return { st with unencodable := st.unencodable + 1 }
    | some rb =>
      let st2 := { st1 with maxLps := Nat.max st1.maxLps cv.levelParams.length }
      pushRec st2 cv.name ckindThm rb
  | .opaqueDecl cv val =>
    let (_, st1) := allocCid st cv.name
    let cidOf := fun k => st1.keyToCid[k]?
    match encodeRecord cidOf st1.ctorMeta st1.indMeta ckindOpaque cv (some val) .opaque 0 0 0 [] with
    | none => return { st with unencodable := st.unencodable + 1 }
    | some rb =>
      let st2 := { st1 with maxLps := Nat.max st1.maxLps cv.levelParams.length }
      pushRec st2 cv.name ckindOpaque rb
  | .indDecl block nP =>
    let mut st1 := st
    -- 1. Pre-allocate CIDs for every member in the inductive block
    let mut formers : Array (ConstantVal .anon) := #[]
    let mut ctors : Array (ConstantVal .anon × Nat × Nat) := #[]
    for ci in block do
      match ci with
      | .projInfo _ => pure ()
      | .indInfo cv _ =>
        let (_, s') := allocCid st1 cv.name
        st1 := s'
        formers := formers.push cv
      | .ctorInfo cv cnP cnF =>
        let (_, s') := allocCid st1 cv.name
        st1 := s'
        ctors := ctors.push (cv, cnP, cnF)
        let parent := (ctorParentKey cv.type).getD cv.name
        st1 := { st1 with ctorMeta := st1.ctorMeta.insert cv.name { parentInd := parent, numParams := cnP, numFields := cnF } }
      | .recInfo cv _ _ _ =>
        let (_, s') := allocCid st1 cv.name
        st1 := s'
      | _ =>
        let (_, s') := allocCid st1 ci.toConstantVal.name
        st1 := s'
    -- 2. Compute structure capabilities & projection tables for single-former/single-ctor inductives
    if formers.size == 1 && ctors.size == 1 then
      let cvT := formers[0]!
      let (cvC, _cnP, cnF) := ctors[0]!
      let effNP := nP
      let totalPis := countPis cvT.type
      let nIdx := totalPis - effNP
      let rSort := resSortOf cvT.type
      let isProp := match Level.isEquiv rSort .zero with | some true => true | _ => false
      let isRec := match cvC.type.stripPis (effNP + cnF) with
        | some (cbs, _) => (cbs.drop effNP).any fun b => b.1.mentionsConst cvT.name
        | none => true
      let isEta := nIdx == 0 && !isProp && !isRec && (cvC.levelParams == cvT.levelParams)
      let isUnitLike := nIdx == 0 && cnF == 0
      let isK := cnF == 0 && isProp
      let proj? :=
        if nIdx == 0 then
          match structProjBodies cvT.name effNP cnF cvC.type with
          | some bodies => some (cvC.name, effNP, cnF, rSort, bodies)
          | none => none
        else none
      let im : IndMeta :=
        { numParams := effNP, numFields := cnF, isK, isEta, isUnitLike
          etaCtor := some cvC.name, resSort := rSort, proj := proj? }
      st1 := { st1 with indMeta := st1.indMeta.insert cvT.name im }
      -- Ensure ctorMeta uses exact `cvT.name` and `effNP`
      st1 := { st1 with ctorMeta := st1.ctorMeta.insert cvC.name { parentInd := cvT.name, numParams := effNP, numFields := cnF } }
    else
      for cvT in formers do
        let im : IndMeta :=
          { numParams := nP, numFields := 0, isK := false, isEta := false, isUnitLike := false
            etaCtor := none, resSort := resSortOf cvT.type, proj := none }
        st1 := { st1 with indMeta := st1.indMeta.insert cvT.name im }
    -- 3. Encode each member of the block
    let cidOf := fun k => st1.keyToCid[k]?
    for ci in block do
      match ci with
      | .projInfo _ => pure ()
      | .indInfo cv _ =>
        match encodeRecord cidOf st1.ctorMeta st1.indMeta ckindInd cv none .opaque nP 0 0 [] with
        | none => st1 := { st1 with unencodable := st1.unencodable + 1 }
        | some rb =>
          st1 := { st1 with maxLps := Nat.max st1.maxLps cv.levelParams.length }
          st1 ← pushRec st1 cv.name ckindInd rb
      | .ctorInfo cv cnP cnF =>
        match encodeRecord cidOf st1.ctorMeta st1.indMeta ckindCtor cv none .opaque cnP cnF 0 [] with
        | none => st1 := { st1 with unencodable := st1.unencodable + 1 }
        | some rb =>
          st1 := { st1 with maxLps := Nat.max st1.maxLps cv.levelParams.length }
          st1 ← pushRec st1 cv.name ckindCtor rb
      | .recInfo cv mI rP rules =>
        match encodeRecord cidOf st1.ctorMeta st1.indMeta ckindRec cv none .opaque nP mI rP rules with
        | none => st1 := { st1 with unencodable := st1.unencodable + 1 }
        | some rb =>
          st1 := { st1 with maxLps := Nat.max st1.maxLps cv.levelParams.length }
          st1 ← pushRec st1 cv.name ckindRec rb
      | _ => pure ()
    return st1

private def parseArgs (args : List String) :
    Option (System.FilePath × System.FilePath × Nat × Bool × Option System.FilePath) :=
  match args with
  | inP :: outP :: maxS :: rest =>
    let rec go (oracle : Bool) (cidMap? : Option System.FilePath) :
        List String → Option (Bool × Option System.FilePath)
      | [] => some (oracle, cidMap?)
      | "--oracle" :: xs => go true cidMap? xs
      | "--cidmap" :: p :: xs => go oracle (some (System.FilePath.mk p)) xs
      | _ => none
    match go false none rest with
    | some (oracle, cidMap?) =>
      some (System.FilePath.mk inP, System.FilePath.mk outP, maxS.toNat!, oracle, cidMap?)
    | none => none
  | _ => none

def main (args : List String) : IO UInt32 := do
  let some (inPath, outPath, maxRecs, useOracle, cidMapPath?) := parseArgs args
    | do
      IO.eprintln "usage: DumpIxk1 <input.ixe> <out.ixkc> <max_records|0> [--oracle] [--cidmap PATH]"
      return 2
  let tStart ← IO.monoNanosNow
  let bytes ← IO.FS.readBinFile inPath
  let table ← IO.ofExcept defaultTable
  let pre ← IO.ofExcept (preludeFor table : Except String (Prelude .anon))
  let loaded ← Benchmarks.Kernel.CheckIxeStream.load bytes table pre (persistent := true)
  let tLoaded ← IO.monoNanosNow
  let loadSec := Float.ofNat (tLoaded - tStart) / 1.0e9
  let ordered := loaded.setup.ordered
  let limit := if maxRecs == 0 then ordered.size else Nat.min maxRecs ordered.size
  let mut ss ← loaded.init

  let handle ← IO.FS.Handle.mk outPath .write
  let hdr0 := pushU32 (pushU32 (Array.emptyWithCapacity 8) ixkcMagic) 0
  handle.write (ByteArray.mk hdr0)
  let cidHandle? ← match cidMapPath? with
    | some p => some <$> IO.FS.Handle.mk p .write
    | none => pure none

  let mut outSt : StreamStateOut := { handle, cidHandle? }
  let mut chk : Checker .anon := {}
  let mut acceptedRecs := 0
  let mut skippedRecs := 0

  for idx in [0:limit] do
    let a := ordered[idx]!
    match ss.read loaded a with
    | .error _ => skippedRecs := skippedRecs + 1
    | .ok rd =>
      if useOracle then
        let (chk', err?) := chk.steps loaded.setup.evidence rd.decls
        match err? with
        | some _ => skippedRecs := skippedRecs + 1
        | none =>
          chk := chk'
          ss := ss.commit a rd
          acceptedRecs := acceptedRecs + 1
          for d in rd.decls do
            outSt ← emitDecl outSt d
      else
        ss := ss.commit a rd
        acceptedRecs := acceptedRecs + 1
        for d in rd.decls do
          outSt ← emitDecl outSt d

  outSt ← flushChunk outSt
  handle.rewind
  let hdrFinal := pushU32 (pushU32 (Array.emptyWithCapacity 8) ixkcMagic) (UInt32.ofNat outSt.numChunks)
  handle.write (ByteArray.mk hdrFinal)
  handle.flush
  if let some ch := cidHandle? then ch.flush

  let tEnd ← IO.monoNanosNow
  let streamSec := Float.ofNat (tEnd - tLoaded) / 1.0e9
  IO.println s!"dump_ixk1 load_s={loadSec} stream_s={streamSec} ordered={ordered.size} accepted_recs={acceptedRecs} skipped_recs={skippedRecs} emitted_decls={outSt.emitted} unencodable={outSt.unencodable} chunks={outSt.numChunks} bytes={outSt.totalBytes} max_lps={outSt.maxLps} max_rec_bytes={outSt.maxRecBytes}"
  return 0
