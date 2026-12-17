import Ix.Ixon
import Ix.KernelCheck.Step
import IxCK.Kernel.X86

/-!
# Real `.ixe` → Chunked `IXKC` Exporter & `IxCK` Differential Oracle (`tools/ixck-x86/DumpIxk1.lean`)

Loads a real `.ixe` artifact (e.g., `InitStd.ixe`), checks the first `N` records
through the unmodified `IxCK` Lean checker (`CheckIxeStep.Checker`), and emits
dense-indexed, DAG-shared `IXKC` chunk files (`<= 2 MiB` / `<= 256` decls per
chunk) suitable for Phase-A installation and Phase-B pthread checking in
`ixck_x86_harness` AND `IxckX86LeanBench`.

Usage (compiled against root `Ix` + `IxCK`):
  lake env lean --run tools/ixck-x86/DumpIxk1.lean <input.ixe> <out.ixkc> <max_records>
-/

open Ix.Kernel Ix.Kernel.Reader Benchmarks.Kernel.CheckIxeStep Ix.Kernel.X86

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
      | .fvar _ _ => none -- declarations are closed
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

private def encodeConstInfo (cidOf : Key .anon → Option ConstId)
    (projMap : Std.HashMap (Key .anon) (ProjTable .anon))
    (ci : ConstantInfo .anon) : Option (Array UInt8) := do
  match ci with
  | .projInfo _ => none -- attached to its parent `indInfo`
  | _ =>
    let cv := ci.toConstantVal
    let cid ← cidOf cv.name
    let lps := cv.levelParams
    let mut enc : DeclEnc := {}
    let (tyIdx, enc1) ← encExpr lps cidOf cv.type enc
    enc := enc1
    let (kind, valIdx, hKind, hHeight, nParams, nFields, rPref, isK, encRules) ←
      match ci with
      | .axiomInfo _ =>
        pure (ckindAxiom, (0 : UInt32), hintOpaque, (0 : UInt32), (0 : UInt32), (0 : UInt32),
              (0 : UInt32), false, #[])
      | .defnInfo _ val hint =>
        let (vi, e2) ← encExpr lps cidOf val enc
        enc := e2
        let (hk, hh) := match hint with
          | .opaque => (hintOpaque, (0 : UInt32))
          | .abbrev => (hintAbbrev, (0 : UInt32))
          | .regular h => (hintRegular, UInt32.ofNat h)
        pure (ckindDefn, vi, hk, hh, 0, 0, 0, false, #[])
      | .thmInfo _ val =>
        let (vi, e2) ← encExpr lps cidOf val enc
        enc := e2
        pure (ckindThm, vi, hintOpaque, 0, 0, 0, 0, false, #[])
      | .indInfo _ caps =>
        pure (ckindInd, 0, hintOpaque, 0, 0, 0, 0, caps.ruleK, #[])
      | .ctorInfo _ np nf =>
        pure (ckindCtor, 0, hintOpaque, 0, UInt32.ofNat np, UInt32.ofNat nf, 0, false, #[])
      | .recInfo _ majIdx rp rules =>
        let mut rls : Array (ConstId × UInt32 × UInt32 × Bool) := #[]
        let mut anyK := false
        for rl in rules do
          let ccid ← cidOf rl.ctor
          let (ri, e2) ← encExpr lps cidOf rl.rhs enc
          enc := e2
          if rl.k then anyK := true
          rls := rls.push (ccid, UInt32.ofNat rl.nfields, ri, rl.k)
        pure (ckindRec, 0, hintOpaque, 0, 0, UInt32.ofNat majIdx, UInt32.ofNat rp, anyK, rls)
      | .projInfo _ => none
    let optProj ← match ci with
      | .indInfo _ _ =>
        match projMap[cv.name]? with
        | none => pure none
        | some tbl =>
          let ccid ← cidOf tbl.ctor
          let mut fidxs : Array UInt32 := Array.emptyWithCapacity tbl.bodies.size
          for body in tbl.bodies do
            let (bi, e2) ← encExpr tbl.levelParams cidOf body enc
            enc := e2
            fidxs := fidxs.push bi
          pure (some (cid, ccid, UInt32.ofNat tbl.numParams, UInt32.ofNat tbl.numFields, fidxs))
      | _ => pure none
    let flags : UInt8 := (if isK then 1 else 0) ||| (if optProj.isSome then 2 else 0)
    let mut b : Array UInt8 := Array.emptyWithCapacity (64 + enc.lvlNodes.size * 9 + enc.exprBytes.size)
    b := pushU8 b kind
    b := pushU32 b cid
    b := pushU32 b (UInt32.ofNat lps.length)
    b := pushU8 b hKind
    b := pushU32 b hHeight
    b := pushU32 b nParams
    b := pushU32 b nFields
    b := pushU32 b rPref
    b := pushU8 b flags
    b := pushU32 b (UInt32.ofNat enc.lvlNodes.size)
    for (tag, a0, a1) in enc.lvlNodes do
      b := pushU32 (pushU32 (pushU8 b tag) a0) a1
    b := pushU32 b (UInt32.ofNat enc.exprCount)
    b := b ++ enc.exprBytes
    b := pushU32 b tyIdx
    b := pushU32 b valIdx
    b := pushU32 b (UInt32.ofNat encRules.size)
    for (ccid, nf, ri, rk) in encRules do
      b := pushU8 (pushU32 (pushU32 (pushU32 b ccid) nf) ri) (if rk then 1 else 0)
    match optProj with
    | none => pure ()
    | some (scid, ccid, np, nf, fidxs) =>
      b := pushU32 (pushU32 (pushU32 (pushU32 b scid) ccid) np) nf
      for fi in fidxs do b := pushU32 b fi
    pure b

private def wrapIxk1Chunk (recs : Array (Array UInt8)) : Array UInt8 := Id.run do
  let mut total := 8
  for r in recs do total := total + r.size
  let mut b := Array.emptyWithCapacity total
  b := pushU32 b ixk1Magic
  b := pushU32 b (UInt32.ofNat recs.size)
  for r in recs do b := b ++ r
  b

def main (args : List String) : IO UInt32 := do
  let (inPath, outPath, maxRecs) ← match args with
    | [i, o, n] => pure (System.FilePath.mk i, System.FilePath.mk o, n.toNat!)
    | _ =>
      IO.eprintln "usage: DumpIxk1 <input.ixe> <out.ixkc> <max_records>"
      return 2
  let bytes ← IO.FS.readBinFile inPath
  let env ← IO.ofExcept (Ixon.deEnv bytes)
  let mut store : RecordStore := {}
  for (a, lc) in env.consts do
    let c ← IO.ofExcept lc.get
    store := store.insert a c
  let table ← IO.ofExcept defaultTable
  let pre ← IO.ofExcept (preludeFor table : Except String (Prelude .anon))
  let hints := Hints.ofStore store env.anonHints
  let st := Benchmarks.Kernel.CheckIxeStep.setup store (env.blobs[·]?) table pre hints.lookup
  let addrs := st.ordered.extract 0 (min maxRecs st.ordered.size)

  let t0 ← IO.monoNanosNow
  let mut chk : Checker .anon := {}
  let mut rState : Reader.State .anon := pre.state
  let mut acceptedRecs := 0
  let mut skippedRecs := 0
  for a in addrs do
    match st.store[a]? with
    | none => skippedRecs := skippedRecs + 1
    | some c =>
      match readRecord st.cx rState a c with
      | .error _ => skippedRecs := skippedRecs + 1
      | .ok r =>
        let (chk', err?) := chk.steps st.evidence r.decls
        match err? with
        | some _ => skippedRecs := skippedRecs + 1
        | none =>
          chk := chk'
          rState := rState.commit r
          acceptedRecs := acceptedRecs + 1
  let t1 ← IO.monoNanosNow
  let ixckSec := Float.ofNat (t1 - t0) / 1.0e9

  -- Reverse `chk.fe.env.consts` to get chronological installation order.
  let chron := chk.fe.env.consts.reverse
  let mut projMap : Std.HashMap (Key .anon) (ProjTable .anon) := {}
  let mut keyToCid : Std.HashMap (Key .anon) ConstId := {}
  let mut nextUser : UInt32 := cidFirstUser
  for ci in chron do
    match ci with
    | .projInfo tbl => projMap := projMap.insert tbl.structName tbl
    | _ =>
      let k := ci.toConstantVal.name
      if !keyToCid.contains k then
        let cid := match k with
          | .role r => (roleToCid? r).getD nextUser
          | _ => nextUser
        keyToCid := keyToCid.insert k cid
        if cid == nextUser then nextUser := nextUser + 1

  let cidOf : Key .anon → Option ConstId := fun k => keyToCid[k]?
  let mut chunks : Array (Array UInt8) := #[]
  let mut curRecs : Array (Array UInt8) := #[]
  let mut curBytes := 8
  let mut emitted := 0
  let mut unencodable := 0
  for ci in chron do
    match ci with
    | .projInfo _ => pure ()
    | _ =>
      match encodeConstInfo cidOf projMap ci with
      | none => unencodable := unencodable + 1
      | some recBytes =>
        if curRecs.size >= 256 || curBytes + recBytes.size > (2 <<< 20) then
          if !curRecs.isEmpty then
            chunks := chunks.push (wrapIxk1Chunk curRecs)
            curRecs := #[]
            curBytes := 8
        curRecs := curRecs.push recBytes
        curBytes := curBytes + recBytes.size
        emitted := emitted + 1
  if !curRecs.isEmpty then
    chunks := chunks.push (wrapIxk1Chunk curRecs)

  -- Write IXKC container
  let mut out := Array.emptyWithCapacity 1024
  out := pushU32 out ixkcMagic
  out := pushU32 out (UInt32.ofNat chunks.size)
  for ch in chunks do
    out := pushU32 out (UInt32.ofNat ch.size)
    out := out ++ ch
  IO.FS.writeBinFile outPath (ByteArray.mk out)
  IO.println s!"dump_ixk1 accepted_recs={acceptedRecs} skipped_recs={skippedRecs} ixck_lean_s={ixckSec} emitted_decls={emitted} unencodable={unencodable} chunks={chunks.size} bytes={out.size}"
  return 0
