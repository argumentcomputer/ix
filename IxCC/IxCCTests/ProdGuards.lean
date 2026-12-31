import IxCCTests.GuardRunner
import IxCC.Cfg.Rc.ArrayUniq
import IxCC.Cli
import IxCC.Exe.Cert.CellsGrounded
import IxCC.Ground.ArrayCheck
import IxCC.IxIR.Encoding
import IxCC.Ixon.Address
import IxCC.Ixon.Univ
import IxCC.Ixon.Uses
import IxCC.Recheck.Codec.CellsCertFile
import IxCC.Recheck.Codec.Cert
import IxCC.Recheck.Codec.CertFile
import IxCC.Recheck.Codec.Frame
import IxCC.Recheck.Codec.Hints
import IxCC.Recheck.Codec.Own
import IxCC.Recheck.Codec.Prim
import IxCC.Recheck.Codec.RcCertFile
import IxCC.Recheck.OptReplayCore
import IxCC.Recheck.RouteCore
import IxCC.Rt.Rc.Array.Procs
import IxCC.Src.AutoHints
import IxCC.Src.Pinned

/-! # Production `#guard` Checks Migrated to Native Execution (`tests-guards`)

Houses all 214 executable `#guard` smoke tests and negative controls migrated out of
the 21 production modules under `IxCC/IxCC/` so they execute natively in `tests-guards`
rather than inside Lean's bytecode interpreter during every downstream build:

1. `IxCC.Cfg.Rc.ArrayUniq` (23 checks)
2. `IxCC.Cli` (3 checks)
3. `IxCC.Exe.Cert.CellsGrounded` (11 checks)
4. `IxCC.Ground.ArrayCheck` (6 checks)
5. `IxCC.IxIR.Encoding` (7 checks)
6. `IxCC.Ixon.Address` (6 checks)
7. `IxCC.Ixon.Univ` (12 checks)
8. `IxCC.Ixon.Uses` (7 checks)
9. `IxCC.Recheck.Codec.CellsCertFile` (7 checks)
10. `IxCC.Recheck.Codec.Cert` (20 checks)
11. `IxCC.Recheck.Codec.CertFile` (4 checks)
12. `IxCC.Recheck.Codec.Frame` (8 checks)
13. `IxCC.Recheck.Codec.Hints` (17 checks)
14. `IxCC.Recheck.Codec.Own` (21 checks)
15. `IxCC.Recheck.Codec.Prim` (14 checks)
16. `IxCC.Recheck.Codec.RcCertFile` (3 checks)
17. `IxCC.Recheck.OptReplayCore` (5 checks)
18. `IxCC.Recheck.Route` (15 checks)
19. `IxCC.Rt.Rc.Array.Procs` (1 check)
20. `IxCC.Src.AutoHints` (9 checks)
21. `IxCC.Src.Pinned` (15 checks)
-/

set_option compiler.extract_closed false

namespace IxCCTests.ProdGuards

open IxCCTests.GuardRunner

/-! ## 1. `IxCC.Cfg.Rc.ArrayUniq` (23 checks) -/

namespace ArrayUniqGuards

open IxCC IxCC.Cfg.Rc.ArrayUniq
open IxCC.Own.Plain (effectiveJUniq)
open IxCC.Cfg.Rc.Native (Layout)
open IxCC.Rt.Rc.Array

private def testLayout : Layout := ⟨1, []⟩

private def stubProc (name : String) (nParams nRes : Nat) : Lir.Func where
  name
  params := List.range nParams
  results := nRes
  blocks := #[{ term := .ret (List.replicate nRes (.imm 1)) }]

private def testStaticFns : ArrStaticFns :=
  let ops : Ops.Fns :=
    { inc := 0, dec := 1, classFor := 0, classWords := 0, alloc := 0, copy := 0, incs := 0 }
  let boxed : ArrWrapperFns :=
    { ops, size := 2, get := 0, set := 0, push := 0, pop := 0, extract := 3,
      copySlice := 0, ofList := 0, consCell := 0, toList := 0 }
  let pk : IxCC.Rt.Rc.Array.PackedKindFns :=
    { ops, get := 0, set := 0, push := 0, pop := 0, extract := 3,
      copySlice := 0, ofList := 0, toList := 0 }
  { boxed, u8 := pk, u32 := pk, u64 := pk, u16 := pk }

private def testWrappersProg : Lir.Program :=
  let stubs := #[
    stubProc "stub_inc" 1 0,
    stubProc "stub_dec" 1 0,
    stubProc "stub_size" 1 1,
    stubProc "stub_extract" 3 1
  ]
  { funcs := stubs ++ (arrUniqProcs 1 testStaticFns).toArray
    main := 4 }

private def mkInlineTestFunc (k : ElemKind) (useEnsure : Bool) : Lir.Func :=
  let (pre, cur1, tmp1, p1, acc1) :=
    if useEnsure then
      expandEnsureUniq false 3 0 9 0 10 [] []
    else
      expandArrSetUniq 1 false 3 0 (.v 1) (.v 2) k 0 10 [] []
  let tail : Lir.Block :=
    { params := p1, body := acc1.reverse.toArray, term := .ret [.v 3] }
  let _ := (cur1, tmp1)
  { name := "caller"
    params := [0, 1, 2]
    results := 1
    blocks := (pre ++ [tail]).toArray }

private def testInlineProg (k : ElemKind) (useEnsure : Bool) : Lir.Program :=
  { funcs := testWrappersProg.funcs.push (mkInlineTestFunc k useEnsure)
    main := testWrappersProg.funcs.size }

private def mkDummyFun (ps : List Fir.Var) : Fir.Fun :=
  { key := .dispatch 0, params := ps.map (·, .tobj), body := .trap, vars := 20 }

private def codeFreshUniq : Own.Plain.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
    (.bind 2 (.prim (.arr .set) [.var 1, .lit (.nat 0), .lit (.nat 7)])
      (.ret (.var 2)))

private def codeSharedParam : Own.Plain.Code :=
  .bind 1 (.prim (.arr .set) [.var 0, .lit (.nat 0), .lit (.nat 7)])
    (.ret (.var 1))

private def codeLoopUniq : Own.Plain.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
    (.jp 0 [2] [] true
      (.bind 3 (.prim (.arr .set) [.var 2, .lit (.nat 0), .lit (.nat 42)])
        (.jmp 0 [.var 3]))
      (.jmp 0 [.var 1]))

private def codeEnsureUniq : Own.Plain.Code :=
  .ensureUnique 1 0
    (.bind 2 (.prim (.arr .set) [.var 1, .lit (.nat 0), .lit (.nat 7)])
      (.ret (.var 2)))

private def codeConflictArms : Own.Plain.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
    (.case 0
      [.mk (.src 0)
        (.act (.dec 0)
          (.bind 5 (.prim (.arr .set) [.var 1, .lit (.nat 0), .lit (.nat 1)])
            (.ret (.var 5))))]
      (some
        (.act (.dec 1)
          (.bind 5 (.prim (.arr .set) [.var 0, .lit (.nat 0), .lit (.nat 2)])
            (.ret (.var 5))))))

def run (r : Runner) : IO Unit := do
  r.check "ArrayUniq.decodeSetUniqKind.boxed" (decodeSetUniqKind testLayout (setUniqId testLayout .boxed) == some .boxed)
  r.check "ArrayUniq.decodeSetUniqKind.w8" (decodeSetUniqKind testLayout (setUniqId testLayout (.packed .w8)) == some (.packed .w8))
  r.check "ArrayUniq.decodeSetUniqKind.w16" (decodeSetUniqKind testLayout (setUniqId testLayout (.packed .w16)) == some (.packed .w16))
  r.check "ArrayUniq.decodeSetUniqKind.w32" (decodeSetUniqKind testLayout (setUniqId testLayout (.packed .w32)) == some (.packed .w32))
  r.check "ArrayUniq.decodeSetUniqKind.w64" (decodeSetUniqKind testLayout (setUniqId testLayout (.packed .w64)) == some (.packed .w64))
  r.check "ArrayUniq.decodeEnsureUniqKind.boxed" (decodeEnsureUniqKind testLayout (ensureUniqId testLayout .boxed) == some .boxed)
  r.check "ArrayUniq.decodeEnsureUniqKind.w8" (decodeEnsureUniqKind testLayout (ensureUniqId testLayout (.packed .w8)) == some (.packed .w8))
  r.check "ArrayUniq.decodeEnsureUniqKind.w16" (decodeEnsureUniqKind testLayout (ensureUniqId testLayout (.packed .w16)) == some (.packed .w16))
  r.check "ArrayUniq.decodeEnsureUniqKind.w32" (decodeEnsureUniqKind testLayout (ensureUniqId testLayout (.packed .w32)) == some (.packed .w32))
  r.check "ArrayUniq.decodeEnsureUniqKind.w64" (decodeEnsureUniqKind testLayout (ensureUniqId testLayout (.packed .w64)) == some (.packed .w64))
  r.check "ArrayUniq.disjointRange107" ((List.range 107).all fun i =>
    (decodeSetUniqKind testLayout (testLayout.init + 3 + i)).isNone &&
    (decodeEnsureUniqKind testLayout (testLayout.init + 3 + i)).isNone)
  r.check "ArrayUniq.wrappersWellFormed" testWrappersProg.splitCriticalEdges.check.isOk
  r.check "ArrayUniq.inline.boxed" (testInlineProg .boxed false).splitCriticalEdges.check.isOk
  r.check "ArrayUniq.inline.w8" (testInlineProg (.packed .w8) false).splitCriticalEdges.check.isOk
  r.check "ArrayUniq.inline.w32" (testInlineProg (.packed .w32) false).splitCriticalEdges.check.isOk
  r.check "ArrayUniq.inline.w64" (testInlineProg (.packed .w64) false).splitCriticalEdges.check.isOk
  r.check "ArrayUniq.inline.ensureW32" (testInlineProg (.packed .w32) true).splitCriticalEdges.check.isOk
  r.check "ArrayUniq.collectFun.freshUniq" ((collectFun (mkDummyFun []) codeFreshUniq).get? 2 == some true)
  r.check "ArrayUniq.collectFun.sharedParam" ((collectFun (mkDummyFun [0]) codeSharedParam).get? 1 == some false)
  r.check "ArrayUniq.collectFun.uniqueParam" ((collectFun (mkDummyFun [0]) codeSharedParam [] .leaf ([true], false)).get? 1 == some true)
  r.check "ArrayUniq.collectFun.loopUniq" ((collectFun (mkDummyFun []) codeLoopUniq
    (jUniqs := effectiveJUniq (mkDummyFun []) codeLoopUniq)).get? 3 == some true)
  r.check "ArrayUniq.collectFun.ensureUniq" ((collectFun (mkDummyFun [0]) codeEnsureUniq).get? 2 == some true)
  r.check "ArrayUniq.collectFun.conflictArms" ((collectFun (mkDummyFun [0]) codeConflictArms).get? 5 == some false)

end ArrayUniqGuards

/-! ## 2. `IxCC.Cli` (3 checks) -/

namespace CliGuards

open IxCC.Cli

def run (r : Runner) : IO Unit := do
  r.check "Cli.reportRoundtrip" <|
    match decodeIxccCompileReport? (encodeIxccCompileReport 0 "compile" "ok" "" #["line1"]) with
    | some (0, "compile", "ok", "", #["line1"]) => true
    | _ => false
  r.check "Cli.reportBadKinds" <|
    ([0x00, 0x01, 0x02, 0x03, 0x4D, 0x52, 0xFF] : List UInt8).all (fun k =>
      (decodeIxccCompileReport? ((encodeIxccCompileReport 0 "compile" "ok" "" #[]).set! 4 k)).isNone)
  r.check "Cli.reportTrailingByte" <|
    (decodeIxccCompileReport? ((encodeIxccCompileReport 0 "compile" "ok" "" #[]).push 0x00)).isNone

end CliGuards

/-! ## 3. `IxCC.Exe.Cert.CellsGrounded` (11 checks) -/

namespace CellsGroundedGuards

open IxCC IxCC.Exe.Cert

def run (r : Runner) : IO Unit := do
  r.check "CellsGrounded.modeNe01" (modeCellsGrounded != 0x01)
  r.check "CellsGrounded.modeNe02" (modeCellsGrounded != 0x02)
  r.check "CellsGrounded.modeV4Ne01" (modeCellsGroundedV4 != 0x01)
  r.check "CellsGrounded.modeV4Ne02" (modeCellsGroundedV4 != 0x02)
  r.check "CellsGrounded.modeV4NeV3" (modeCellsGroundedV4 != modeCellsGrounded)
  r.check "CellsGrounded.payloadRoundtrip1" <|
    let sample : CellsGroundedPayload := {
      isOpt := true
      isaV3 := false
      isStdin := false
      stack := 1048576
      region := 4194304
      rootNames := ["Main.entry"]
      claimBytes := ByteArray.mk #[1, 2, 3]
      certBytes := ByteArray.mk #[4, 5]
      envBytes := ByteArray.mk #[6]
      eqBytes := ByteArray.empty
      shapeBytes := ByteArray.mk #[7, 8, 9]
    }
    match CellsGroundedPayload.decode (CellsGroundedPayload.encode sample) with
    | .ok p => p == sample
    | .error _ => false
  r.check "CellsGrounded.payloadRoundtrip2" <|
    let sample : CellsGroundedPayload := {
      isOpt := true
      isaV3 := true
      isStdin := true
      stack := 1048576
      region := 4194304
      rootNames := ["Main.verify"]
      claimBytes := ByteArray.mk #[1, 2, 3]
      certBytes := ByteArray.mk #[4, 5]
      envBytes := ByteArray.mk #[6]
      eqBytes := ByteArray.mk #[10]
      shapeBytes := ByteArray.mk #[7, 8, 9]
    }
    match CellsGroundedPayload.decode (CellsGroundedPayload.encode sample) with
    | .ok p => p == sample
    | .error _ => false
  r.check "CellsGrounded.payloadV4Roundtrip" <|
    let sample4 : CellsGroundedPayloadV4 := {
      isOpt := true
      isaTarget := .avx512
      requiredFeatures := 0x00FFFFFF
      isStdin := true
      stack := 1048576
      region := 4194304
      rootNames := ["Main.verifyAvx512"]
      claimBytes := ByteArray.mk #[1, 2, 3]
      certBytes := ByteArray.mk #[4, 5]
      envBytes := ByteArray.mk #[6]
      eqBytes := ByteArray.mk #[10]
      shapeBytes := ByteArray.mk #[7, 8, 9]
    }
    match CellsGroundedPayloadV4.decode (CellsGroundedPayloadV4.encode sample4) with
    | .ok p => p == sample4
    | .error _ => false
  r.check "CellsGrounded.rejectMode01" ((CellsGroundedPayload.decode (X86.Exe.Cert.certMagic ++ ByteArray.mk #[0x01])).isOk == false)
  r.check "CellsGrounded.rejectMode02" ((CellsGroundedPayload.decode (X86.Exe.Cert.certMagic ++ ByteArray.mk #[0x02])).isOk == false)
  r.check "CellsGrounded.rejectV4Mode03" ((CellsGroundedPayloadV4.decode (X86.Exe.Cert.certMagic ++ ByteArray.mk #[0x03])).isOk == false)

end CellsGroundedGuards

/-! ## 4. `IxCC.Ground.ArrayCheck` (6 checks) -/

namespace GroundArrayCheckGuards

open IxCC.Grounding Ix.Kernel

private def nrTk : TowKeys :=
  { ty := charName, ofNat := stringName, u := boolTrueName, b := boolFalseName,
    f := eqReflName, le := eqName }

private def nrAk : ArrayKeys :=
  { array := listName, arrayMk := listNilName, toList := listConsName, lvlParam := 0 }

private def nrAx (k : KKey) (T : KExpr) : ConstantInfo .anon :=
  .axiomInfo { name := k, levelParams := [], type := T }

private def nrThm (k : KKey) (T : KExpr) : ConstantInfo .anon :=
  .thmInfo { name := k, levelParams := [], type := T } (.sort .zero)

private def nrToOnlyEnv : KEnv :=
  { consts := [
      nrAx natSubName (toTyK nrTk nrAk []),
      nrThm natPowName (toZeroK nrTk nrAk natSubName),
      nrThm natGcdName (toSuccK nrTk nrAk natSubName []),
      nrAx (primKey .mod) natK,
      nrAx (primKey .div) natK] }

private def nrOfOnlyEnv : KEnv :=
  { consts := [
      nrAx natBeqName (ofTyK nrTk nrAk []),
      nrThm natBleName (ofNilK nrTk nrAk natBeqName),
      nrThm natLandName (ofConsK nrTk nrAk natBeqName []),
      nrAx (primKey .add) natK,
      nrAx (primKey .mul) natK,
      nrAx (primKey .mod) natK] }

def run (r : Runner) : IO Unit := do
  r.check "Ground.ArrayCheck.toOnly.ok" (natRepOpB nrToOnlyEnv nrTk nrAk natSubName .toLimbs natGcdName)
  r.check "Ground.ArrayCheck.toOnly.noOf" (!natRepOpB nrToOnlyEnv nrTk nrAk natBeqName .ofLimbs natLandName)
  r.check "Ground.ArrayCheck.toOnly.badThm" (!natRepOpB nrToOnlyEnv nrTk nrAk natSubName .toLimbs natPowName)
  r.check "Ground.ArrayCheck.ofOnly.ok" (natRepOpB nrOfOnlyEnv nrTk nrAk natBeqName .ofLimbs natLandName)
  r.check "Ground.ArrayCheck.ofOnly.noTo" (!natRepOpB nrOfOnlyEnv nrTk nrAk natSubName .toLimbs natGcdName)
  r.check "Ground.ArrayCheck.ofOnly.badThm" (!natRepOpB nrOfOnlyEnv nrTk nrAk natBeqName .ofLimbs natBleName)

end GroundArrayCheckGuards

/-! ## 5. `IxCC.IxIR.Encoding` (7 checks) -/

namespace IxIREncodingGuards

open IxCC.IxIR.Encoding

def run (r : Runner) : IO Unit := do
  r.check "IxIR.Encoding.nat0" (nat 0 == ByteArray.mk #[0])
  r.check "IxIR.Encoding.nat127" (nat 127 == ByteArray.mk #[127])
  r.check "IxIR.Encoding.nat128" (nat 128 == ByteArray.mk #[128, 1])
  r.check "IxIR.Encoding.nat255" (nat 255 == ByteArray.mk #[255, 1])
  r.check "IxIR.Encoding.nat16384" (nat 16384 == ByteArray.mk #[128, 128, 1])
  r.check "IxIR.Encoding.nat2p64" (nat (2 ^ 64) ==
    ByteArray.mk #[128, 128, 128, 128, 128, 128, 128, 128, 128, 2])
  r.check "IxIR.Encoding.array" (array nat #[1, 128] == ByteArray.mk #[2, 1, 128, 1])

end IxIREncodingGuards

/-! ## 6. `IxCC.Ixon.Address` (6 checks) -/

namespace IxonAddressGuards

open IxCC.Ixon

private def bytes (n : Nat) (b : UInt8) : ByteArray :=
  ⟨(List.replicate n b).toArray⟩

private def rejects (input : ByteArray) : Bool :=
  match (de input : Except String IxCC.Ixon.Address) with
  | .ok _ => false
  | .error _ => true

def run (r : Runner) : IO Unit := do
  r.check "Ixon.Address.len63" (IxCC.Ixon.Address.ofBytes? (bytes 63 0xAA)).isNone
  r.check "Ixon.Address.len64" (IxCC.Ixon.Address.ofBytes? (bytes 64 0xAA)).isSome
  r.check "Ixon.Address.len65" (IxCC.Ixon.Address.ofBytes? (bytes 65 0xAA)).isNone
  r.check "Ixon.Address.serReplicate" (ser (IxCC.Ixon.Address.replicate 0xAB) == bytes 64 0xAB)
  r.check "Ixon.Address.rejects63" (rejects (bytes 63 0xAB))
  r.check "Ixon.Address.rejects65" (rejects (bytes 65 0xAB))

end IxonAddressGuards

/-! ## 7. `IxCC.Ixon.Univ` (12 checks) -/

namespace IxonUnivGuards

open IxCC.Ixon

private def univRoundtrips (u : Univ) : Bool :=
  match (de (ser u) : Except String Univ) with
  | .ok u' => u' == u
  | .error _ => false

private def chunkedSucc : Univ :=
  Univ.addSucc (maxSuccExpansion + 1) .zero

private def univRejects (bytes : Array UInt8) : Bool :=
  match (de (ByteArray.mk bytes) : Except String Univ) with
  | .ok _ => false
  | .error _ => true

private def oversizedSucc : ByteArray := runPut do
  putTag2 ⟨Univ.FLAG_ZERO_SUCC, (maxSuccExpansion + 1).toUInt64⟩
  putTag2 ⟨Univ.FLAG_ZERO_SUCC, 0⟩

def run (r : Runner) : IO Unit := do
  r.check "Ixon.Univ.rtZero" (univRoundtrips .zero)
  r.check "Ixon.Univ.rtSucc2" (univRoundtrips (.succ (.succ .zero)))
  r.check "Ixon.Univ.rtSuccMax" (univRoundtrips (.succ (.max (.var 0) (.var 1))))
  r.check "Ixon.Univ.rtMaxSucc" (univRoundtrips (.max (.var 0) (.succ (.var 1))))
  r.check "Ixon.Univ.rtImax" (univRoundtrips (.imax .zero (.var 40)))
  r.check "Ixon.Univ.chunkedSuccBytes" (ser chunkedSucc == ByteArray.mk #[0x21, 0x00, 0x10, 0x01, 0x00])
  r.check "Ixon.Univ.chunkedSuccRt" (univRoundtrips chunkedSucc)
  r.check "Ixon.Univ.rejectNonCanonSucc" (univRejects #[0x01, 0x01, 0x00])
  r.check "Ixon.Univ.rejectMaxSmallSize" (univRejects #[0x41, 0x00, 0x00])
  r.check "Ixon.Univ.rejectImaxSmallSize" (univRejects #[0x81, 0x00, 0x00])
  r.check "Ixon.Univ.rejectMaxLargeSize" (univRejects #[0x60, 0x20, 0x00, 0x00])
  r.check "Ixon.Univ.rejectOversizedSucc" <|
    match (de oversizedSucc : Except String Univ) with
    | .error msg => msg == s!"getUniv: succ expansion {maxSuccExpansion + 1} exceeds limit {maxSuccExpansion}"
    | .ok _ => false

end IxonUnivGuards

/-! ## 8. `IxCC.Ixon.Uses` (7 checks) -/

namespace IxonUsesGuards

open IxCC.Ixon

def run (r : Runner) : IO Unit := do
  r.check "Ixon.Uses.addOnceOnce" (Usage.add .once .once == .many)
  r.check "Ixon.Uses.mulErasedMany" (Usage.mul .erased .many == .erased)
  r.check "Ixon.Uses.mulOnceOnce" (Usage.mul .once .once == .once)
  r.check "Ixon.Uses.coversOnceErased" (Usage.covers .once .erased)
  r.check "Ixon.Uses.coversManyOnce" (Usage.covers .many .once)
  r.check "Ixon.Uses.notCoversOnceMany" (!(Usage.covers .once .many))
  r.check "Ixon.Uses.notCoversErasedOnce" (!(Usage.covers .erased .once))

end IxonUsesGuards

/-! ## 9. `IxCC.Recheck.Codec.CellsCertFile` (7 checks) -/

namespace CellsCertFileGuards

open IxCC.Recheck IxCC.Recheck.RcReplay

private def ownCellsSample : IxCC.Own.Plain.Certificate.Proposal :=
  { format := .natCells, bodies := .node (some (.seq [.bind] .ret)) .leaf .leaf
    borrows := .node (some [true]) .leaf .leaf }

def run (r : Runner) : IO Unit := do
  r.check "CellsCertFile.roundtrip" (decodeCells (encodeCells { base := {}, own := ownCellsSample })).isOk
  r.check "CellsCertFile.optRoundtrip" (decodeCellsOpt (encodeCellsOpt
    { cells := { base := {}, own := ownCellsSample }, trace := [] })).isOk
  r.check "CellsCertFile.crossOptIntoPlain" ((decodeCells (encodeCellsOpt
    { cells := { base := {}, own := ownCellsSample }, trace := [] })).isOk == false)
  r.check "CellsCertFile.crossPlainIntoOpt" ((decodeCellsOpt (encodeCells { base := {}, own := ownCellsSample })).isOk == false)
  r.check "CellsCertFile.crossRcIntoCells" ((decodeCells (RcReplay.Cert.toBytes { base := {}, own := ownCellsSample })).isOk == false)
  r.check "CellsCertFile.empty" ((decodeCells ByteArray.empty).isOk == false)
  r.check "CellsCertFile.optEmpty" ((decodeCellsOpt ByteArray.empty).isOk == false)

end CellsCertFileGuards

/-! ## 10. `IxCC.Recheck.Codec.Cert` (20 checks) -/

namespace CodecCertGuards

open IxCC IxCC.Recheck IxCC.Recheck.Codec

private def sample : Cert :=
  { table := { resolve := [(3, .prim (Src.PrimOp.all.headD default)), (4, .case), (5, .eqn 9),
                 (6, .csimp 1 2)]
               recKind := [7], lazy := [(8, 2)], inline := [1], opaqueByValue := [2]
               guess := [(3, { checker := 4, arity := 1, thm := 5, comp? := some 9 })] }
    relevance := { consts := Src.NatMap.ofList [(1, { result := .rel, params := [.type] })]
                   ctors := Src.NatMap.ofList [(2, { fields := [.keep, .proof (.allZero [0])] })]
                   nodes := [(.rule 1 2, [.lam .rel .never, .arg (.proof (.allZero [1]))])] }
    mid := { steps := [.prune] }
    alloc := [{ numSlots := 4096, blocks := [{ locs := [[.reg .rax, .slot 3]], termLocs := [.inArg 1]
                                               edits := [(0, .move (.reg .r15) (.outArg 2))]
                                               cert := [(.slot 0, [1, 2])] }] }]
    frames := [{ size := 16, slotOff := [8], saveOff := [(.rbx, 0)], outArgs := 0 }]
    order := [[0, 2, 1]]
    allowRbp := true }

def run (r : Runner) : IO Unit := do
  r.check "Codec.Cert.sampleRt" ((decodeAll getCert ⟨(putCert sample).toArray⟩).map putCert == some (putCert sample))
  r.check "Codec.Cert.emptyRt" ((decodeAll getCert ⟨(putCert {}).toArray⟩).map putCert == some (putCert {}))
  r.check "Codec.Cert.allowRbp" ((decodeAll getCert ⟨(putCert sample).toArray⟩).map (·.allowRbp) == some true)
  r.check "Codec.Cert.trailingByte" (decodeAll getCert ⟨((putCert sample) ++ [0]).toArray⟩).isNone
  r.check "Codec.Cert.truncated" (decodeAll getCert ⟨(putCert sample).dropLast.toArray⟩).isNone
  r.check "Codec.Cert.emptyBytes" (decodeAll getCert ByteArray.empty).isNone
  r.check "Codec.Cert.badRel" (getRel [2, 0] == none)
  r.check "Codec.Cert.badFieldClass" (getFieldClass [2, 0] == none)
  r.check "Codec.Cert.goodRel" (getRel [2, 1, 0]).isSome
  r.check "Codec.Cert.termKeyTooBig" (getTermKey (0 :: putNat (maxNatMapKey + 1)) == none)
  r.check "Codec.Cert.termKeyMax" (getTermKey (0 :: putNat maxNatMapKey)).isSome
  r.check "Codec.Cert.outputSlotsTooBig" (getOutput (putNat 4097 ++ [0])).isNone
  r.check "Codec.Cert.outputSlotsMax" (getOutput (putNat 4096 ++ [0])).isSome
  r.check "Codec.Cert.entryPrimOob" (getEntry (0 :: putNat Src.PrimOp.all.length)).isNone
  r.check "Codec.Cert.entryTagOob" (getEntry [7]).isNone
  r.check "Codec.Cert.gprOob" (getGpr [16]).isNone
  r.check "Codec.Cert.gprR15" ((getGpr [15]).map (·.1) == some .r15)
  r.check "Codec.Cert.midTooManySteps" (getMid (putParams {} ++ putNat 65 ++ List.replicate 65 3 ++ [0])).isNone
  r.check "Codec.Cert.midMaxSteps" (getMid (putParams {} ++ putNat 64 ++ List.replicate 64 3 ++ [0])).isSome
  r.check "Codec.Cert.stepRoundsTooBig" (getStep (0 :: putNats (List.replicate 1 (Anf.Shrink.maxCertRounds + 1)))).isNone

end CodecCertGuards

/-! ## 11. `IxCC.Recheck.Codec.CertFile` (4 checks) -/

namespace CodecCertFileGuards

open IxCC.Recheck IxCC.Recheck.Codec

def run (r : Runner) : IO Unit := do
  r.check "Codec.CertFile.emptyRt" (Cert.ofBytes (Cert.toBytes {})).isOk
  r.check "Codec.CertFile.allowRbp" ((Cert.ofBytes (Cert.toBytes { allowRbp := true })).toOption.map (·.allowRbp) == some true)
  r.check "Codec.CertFile.wrongRoute" ((Cert.ofBytes (frame .rc (putCert {}))).isOk == false)
  r.check "Codec.CertFile.emptyBytes" ((Cert.ofBytes ByteArray.empty).isOk == false)

end CodecCertFileGuards

/-! ## 12. `IxCC.Recheck.Codec.Frame` (8 checks) -/

namespace CodecFrameGuards

open IxCC.Recheck.Codec

private def unitFile (bs : List UInt8) : Option Unit :=
  readFrame .plain (fun () => []) (fun r => some ((), r)) ⟨bs.toArray⟩

def run (r : Runner) : IO Unit := do
  r.check "Codec.Frame.valid" (unitFile (certMagic ++ [certVersion, 0]) == some ())
  r.check "Codec.Frame.badMagic" (unitFile (([0x49, 0x58, 0x43, 0x44] : List UInt8) ++ [certVersion, 0]) == none)
  r.check "Codec.Frame.badVersion" (unitFile (certMagic ++ [certVersion + 1, 0]) == none)
  r.check "Codec.Frame.badRoute" (unitFile (certMagic ++ [certVersion, 1]) == none)
  r.check "Codec.Frame.trailing" (unitFile (certMagic ++ [certVersion, 0, 0]) == none)
  r.check "Codec.Frame.truncated" (unitFile (certMagic ++ [certVersion]) == none)
  r.check "Codec.Frame.routeOfRcOpt" (routeOf? (frame .rcOpt []) == some .rcOpt)
  r.check "Codec.Frame.routeOfInvalid" (routeOf? ⟨(certMagic ++ [certVersion, 4]).toArray⟩ == none)

end CodecFrameGuards

/-! ## 13. `IxCC.Recheck.Codec.Hints` (17 checks) -/

namespace CodecHintsGuards

open IxCC IxCC.Recheck.Codec
open IxCC.Src (Hints)

private def addr (b : UInt8) : Ixon.Address :=
  ⟨⟨(List.replicate 64 b).toArray⟩, by simp [ByteArray.size]⟩

private def sample : Hints :=
  { roots := #[(addr 1, some "main"), (addr 2, none)]
    proposals := #[
      { kind := .eqn, subject := addr 3, theorem? := some (addr 4), name? := some "f" },
      { kind := .limb, subject := addr 5, theorem? := some (addr 6) },
      { kind := .csimp, subject := addr 11, target? := some (addr 12),
        theorem? := some (addr 13), name? := some "c" },
      { kind := .guess, subject := addr 7, checker? := some (addr 8), theorem? := some (addr 9),
        comp? := some (addr 10), name? := some "g" }] }

def run (r : Runner) : IO Unit := do
  r.check "Codec.Hints.rt" ((Src.Hints.decode (Src.Hints.encode sample)).map (putHints ·) == some (putHints sample))
  r.check "Codec.Hints.proposalSize" ((Src.Hints.decode (Src.Hints.encode sample)).map (·.proposals.size) == some 4)
  r.check "Codec.Hints.emptyRt" ((Src.Hints.decode (Src.Hints.encode {})).map (·.roots.size) == some 0)
  r.check "Codec.Hints.trailing" (Src.Hints.decode ⟨(Src.Hints.encode sample).data.push 0⟩).isNone
  r.check "Codec.Hints.truncated" (Src.Hints.decode ⟨(Src.Hints.encode sample).data.pop⟩).isNone
  r.check "Codec.Hints.fits" (Src.Hints.fits sample)
  r.check "Codec.Hints.ofBytesRt" ((Src.Hints.ofBytes (Src.Hints.encode sample)).toOption.map (putHints ·) ==
    some (putHints sample))
  r.check "Codec.Hints.csimpTarget" ((Src.Hints.ofBytes (Src.Hints.encode sample)).toOption.map
    (fun h => h.proposals[2]?.map fun p => (p.kind, p.target? == some (addr 12))) ==
    some (some (.csimp, true)))
  r.check "Codec.Hints.csimpMissingTarget" (!proposalFits { kind := .csimp, subject := addr 11, theorem? := some (addr 13) })
  r.check "Codec.Hints.ofBytesTrailing" (!(Src.Hints.ofBytes ⟨(Src.Hints.encode sample).data.push 0⟩ matches .ok _))
  r.check "Codec.Hints.unsortedProposals" (!Src.Hints.fits { sample with proposals := sample.proposals.reverse })
  r.check "Codec.Hints.addrShort" (getAddress (List.replicate 63 0)).isNone
  r.check "Codec.Hints.kindCsimpRt" (getTheoremKind (putTheoremKind .csimp) == some (.csimp, []))
  r.check "Codec.Hints.kindCsimpByte" (getTheoremKind [3] == some (.csimp, []))
  r.check "Codec.Hints.kindOob" (getTheoremKind [4]).isNone
  r.check "Codec.Hints.nameBadUtf8" (getName [2, 0xC3, 0x28]).isNone
  r.check "Codec.Hints.nameHi" ((getName [2, 0x68, 0x69]).map (·.1) == some "hi")

end CodecHintsGuards

/-! ## 14. `IxCC.Recheck.Codec.Own` (21 checks) -/

namespace CodecOwnGuards

open IxCC.Recheck.Codec IxCC.Recheck.Codec.Own
open IxCC.Own.Plain.Certificate (Proposal)

def run (r : Runner) : IO Unit := do
  r.check "Codec.Own.sampleFits" sampleProposal.fits
  r.check "Codec.Own.sampleRt" ((Proposal.decode sampleProposal.encode).map (putProposal ·) == some sampleBytes)
  r.check "Codec.Own.v1Leaf" (Proposal.decode (Proposal.encode {format := .v1, bodies := .leaf})).isSome
  r.check "Codec.Own.allPrefixesRejected" ((List.range sampleBytes.length).all fun n =>
    (Proposal.decode ⟨(sampleBytes.take n).toArray⟩).isNone)
  r.check "Codec.Own.trailingByte" (Proposal.decode ⟨(sampleBytes ++ [0]).toArray⟩).isNone
  r.check "Codec.Own.badFormat" (Proposal.decode ⟨#[4, 0, 0, 0]⟩).isNone
  r.check "Codec.Own.badSkelTag" (Proposal.decode ⟨#[0, 1, 1, 13, 0, 0, 0, 0]⟩).isNone
  r.check "Codec.Own.badStepTag" (Proposal.decode ⟨#[0, 1, 1, 0, 1, 6, 10, 0, 0, 0, 0]⟩).isNone
  r.check "Codec.Own.badMapTag" (Proposal.decode ⟨#[0, 2, 0, 0]⟩).isNone
  r.check "Codec.Own.minimalV1" ((Proposal.decode ⟨#[0, 0, 0, 0]⟩).map (·.format == .v1) == some true)
  r.check "Codec.Own.natBoundDecode" (Proposal.decode (Proposal.encode
    { format := .v2, bodies := .node (some (.act (.dec natBound) .ret)) .leaf .leaf })).isNone
  r.check "Codec.Own.natBoundFits" (!(({ format := .v2, bodies := .node (some (.act (.dec natBound) .ret)) .leaf .leaf } : Proposal).fits))
  r.check "Codec.Own.natBoundRaw" (Proposal.decode ⟨(#[0, 1, 1, 1, 1] ++ (putNat natBound).toArray ++ #[10, 0, 0, 0, 0])⟩).isNone
  r.check "Codec.Own.natBoundMinus1Raw" (Proposal.decode ⟨(#[0, 1, 1, 1, 1] ++ (putNat (natBound - 1)).toArray ++ #[10, 0, 0, 0, 0])⟩).isSome
  r.check "Codec.Own.nonShortestNat" (Proposal.decode ⟨#[0, 1, 1, 1, 1, 0x83, 0x00, 10, 0, 0, 0, 0]⟩).isNone
  r.check "Codec.Own.shortestNat" (Proposal.decode ⟨#[0, 1, 1, 1, 1, 3, 10, 0, 0, 0, 0]⟩).isSome
  r.check "Codec.Own.badBoolByte" (Proposal.decode ⟨#[0, 1, 1, 4, 1, 2, 10, 0, 0, 0, 0]⟩).isNone
  r.check "Codec.Own.badOptionByte" (Proposal.decode ⟨#[0, 1, 2, 0, 0, 0, 0]⟩).isNone
  r.check "Codec.Own.maxDepthOk" (Proposal.decode ⟨(#[0, 1, 1] ++ (List.replicate (IxCC.Own.Plain.Certificate.maxDepth - 2) 2).toArray ++
    #[10, 0, 0, 0, 0])⟩).isSome
  r.check "Codec.Own.maxDepthExceeded" (Proposal.decode ⟨(#[0, 1, 1] ++ (List.replicate (IxCC.Own.Plain.Certificate.maxDepth - 1) 2).toArray ++
    #[10, 0, 0, 0, 0])⟩).isNone
  r.check "Codec.Own.listLenPastEnd" (Proposal.decode ⟨#[0, 1, 1, 9, 50, 10, 0, 0, 0, 0]⟩).isNone

end CodecOwnGuards

/-! ## 15. `IxCC.Recheck.Codec.Prim` (14 checks) -/

namespace CodecPrimGuards

open IxCC.Recheck.Codec

def run (r : Runner) : IO Unit := do
  r.check "Codec.Prim.getNatEmpty" (getNat [] == none)
  r.check "Codec.Prim.getNatTrunc" (getNat [0x80] == none)
  r.check "Codec.Prim.getNatNonCanon0" (getNat [0x80, 0x00] == none)
  r.check "Codec.Prim.getNatNonCanonFF" (getNat [0xFF, 0x00] == none)
  r.check "Codec.Prim.getNat128" (getNat [0x80, 0x01] == some (128, []))
  r.check "Codec.Prim.getNat11Bytes" (getNat (List.replicate 10 0xFF ++ [0x01]) == none)
  r.check "Codec.Prim.getNat10Bytes" (getNat (List.replicate 9 0xFF ++ [0x01]) == some (2 * 128 ^ 9 - 1, []))
  r.check "Codec.Prim.getBool2" (getBool [2] == none)
  r.check "Codec.Prim.getListShort" (getList getNat [3, 1, 2] == none)
  r.check "Codec.Prim.getListHuge" (getList getNat [200, 1] == none)
  r.check "Codec.Prim.getListOk" (getList getNat [2, 1, 2] == some ([1, 2], []))
  r.check "Codec.Prim.decodeAllTrailing" (decodeAll getNat ⟨#[5, 0]⟩ == none)
  r.check "Codec.Prim.decodeAllOk" (decodeAll getNat ⟨#[5]⟩ == some 5)
  r.check "Codec.Prim.getOption2" (getOption getNat [2, 0] == none)

end CodecPrimGuards

/-! ## 16. `IxCC.Recheck.Codec.RcCertFile` (3 checks) -/

namespace RcCertFileGuards

open IxCC.Recheck IxCC.Recheck.Codec IxCC.Recheck.RcReplay

private def ownSample : IxCC.Own.Plain.Certificate.Proposal :=
  { format := .v3, bodies := .node (some (.seq [.bind] .ret)) .leaf .leaf
    borrows := .node (some [true]) .leaf .leaf }

def run (r : Runner) : IO Unit := do
  r.check "RcCertFile.rt" (RcReplay.Cert.ofBytes (RcReplay.Cert.toBytes { base := {}, own := ownSample })).isOk
  r.check "RcCertFile.rejectPlain" ((RcReplay.Cert.ofBytes (IxCC.Recheck.Cert.toBytes {})).isOk == false)
  r.check "RcCertFile.rejectPlainInRcFrame" ((RcReplay.Cert.ofBytes (frame .rc (putCert {}))).isOk == false)

end RcCertFileGuards

/-! ## 17. `IxCC.Recheck.OptReplayCore` (5 checks) -/

namespace OptReplayCoreGuards

open IxCC IxCC.Recheck IxCC.Recheck.OptReplay

def run (r : Runner) : IO Unit := do
  r.check "OptReplayCore.traceRoundtrip" <|
    let p : Lir.Program := {
      main := 0
      funcs := #[{
        name := "f", params := [0, 1], results := 1, conv := .sysvExport "cx_f"
        blocks := #[{
          params := [2]
          body := #[
            .assign 3 (.bin .add .w64 (.v 0) (.imm 42)),
            .assign 4 (.load .w64 .zero { base := some .ctx, index := some (1, .eight), disp := -16 }),
            .limb 5 6 (.mulWide64 (.v 3) (.v 4)),
            .store .w32 { base := some (.v 0), disp := 8 } (.v 5),
            .call [7] 0 [.v 6]
          ]
          term := .br .ult .w64 (.v 7) (.imm 10) { target := 0, args := [.v 7] } { target := 1 }
          cold := false
        }, {
          term := .ret [.v 2]
          cold := true
        }]
      }]
    }
    let plan : Lir.Opt.ProgPlan := {
      funcs := #[some {
        blocks := #[some {
          target := 0
          entryInv := {
            srcDef := [0, 1]
            tgtOf := [(0, .reg 0), (1, .bin .add .w64 (.reg 1) (.imm 1))]
            srcEq := [(2, .ctx)]
            facts := [{ cond := .ne, width := .w64, lhs := .reg 0, rhs := .imm 0, result := true }]
          }
          afterCalls := [{ srcDef := [7], tgtOf := [(7, .reg 7)] }]
        }, none]
        extra := [(1, {
          target := 2
          entryInv := {
            srcDef := [0]
            tgtOf := [(0, .reg 0)]
            facts := [{ cond := .ult, width := .w64, lhs := .reg 0, rhs := .imm 16, result := true }]
          }
        })]
      }]
    }
    let F := p.funcs[0]!
    let pt := Lir.Opt.FuncPatch.diff F { F with blocks := F.blocks.push { term := .ret [.v 0] } }
    let fp := plan.funcs[0]!.get!
    let trace : Lir.Opt.Trace :=
      [.inlineCall 0 1 2, .inlineTail 0 3, .versionOddFunc 0 [1, 2], .versionOddLoop 0 1 [0] [3],
       .ifConv 0 4 [{ runs := [.lit 0] }, { parent := some 0, runs := [.copy 0 1, .lit 2] }],
       .unroll 0 1 3, .stripMine 0 1 2 3 4 5, .mergeJump 0 1 2, .relabel 0 [0], .splitEdges 0,
       .sinkLoad 0 1 2 3 .w32 .zero { base := some (.v 0), disp := 8 } 4 #[true, false] (some (5, 6))
         #[false], .check 0 pt (Lir.Opt.PlanCode.literal fp)]
    let cert : OptReplayCert := { base := {}, trace }
    match OptReplayCert.ofBytes cert.toBytes with
    | .ok c => c.trace == trace
    | .error _ => false
  r.check "OptReplayCore.rcOptRoundtrip" <|
    let rc : RcOptReplayCert :=
      { rc := { base := {}, own := { format := .v1, bodies := .node (some .ret) .leaf .leaf } },
        trace := [.splitEdges 0] }
    match RcOptReplayCert.ofBytes rc.toBytes with
    | .ok c => c.trace == rc.trace
    | .error _ => false
  r.check "OptReplayCore.rejectPlain" ((OptReplayCert.ofBytes (IxCC.Recheck.Cert.toBytes {})).isOk == false)
  r.check "OptReplayCore.rejectOptAsRcOpt" ((RcOptReplayCert.ofBytes (OptReplayCert.toBytes { base := {}, trace := [] })).isOk == false)
  r.check "OptReplayCore.rejectTruncTrace" ((OptReplayCert.ofBytes (Codec.frame .opt (Codec.putCert {} ++ [5, 0]))).isOk == false)

end OptReplayCoreGuards

/-! ## 18. `IxCC.Recheck.Route` (15 checks) -/

namespace RecheckRouteGuards

open IxCC IxCC.Recheck IxCC.Recheck.Codec

private def sameBytes (a : Except Err RouteCert) (b : RouteCert) : Bool :=
  (a.toOption.map fun x => x.toBytes.data.toList) == some b.toBytes.data.toList

private def ownSample : IxCC.Own.Plain.Certificate.Proposal :=
  { format := .v3, bodies := .node (some (.seq [.bind] .ret)) .leaf .leaf
    borrows := .node (some [true]) .leaf .leaf }

def run (r : Runner) : IO Unit := do
  r.check "Recheck.Route.plainRt" (sameBytes (RouteCert.ofBytes (RouteCert.toBytes (.plain {}))) (.plain {}))
  r.check "Recheck.Route.optRt" (sameBytes (RouteCert.ofBytes (RouteCert.toBytes (.opt { base := {}, trace := [] })))
    (.opt { base := {}, trace := [] }))
  r.check "Recheck.Route.rcRt" (sameBytes (RouteCert.ofBytes (RouteCert.toBytes (.rc { base := { allowRbp := true }, own := ownSample })))
    (.rc { base := { allowRbp := true }, own := ownSample }))
  r.check "Recheck.Route.rcOptRt" (sameBytes (RouteCert.ofBytes (RouteCert.toBytes (.rcOpt { rc := { base := {}, own := ownSample }, trace := [] })))
    (.rcOpt { rc := { base := {}, own := ownSample }, trace := [] }))
  r.check "Recheck.Route.routeTag" ((RouteCert.ofBytes (RouteCert.toBytes (.rc { base := {}, own := ownSample }))).toOption.map (·.route) == some .rc)
  r.check "Recheck.Route.rcRelabelPlain" (RouteCert.ofBytes (frame .plain (putRcCert { base := {}, own := ownSample }))).toOption.isNone
  r.check "Recheck.Route.badMagic" (RouteCert.ofBytes ⟨(([0x49, 0x58, 0x43, 0x44] : List UInt8) ++ [certVersion, 0] ++ putCert {}).toArray⟩).toOption.isNone
  r.check "Recheck.Route.badVersion" (RouteCert.ofBytes ⟨(certMagic ++ [certVersion + 1, 0] ++ putCert {}).toArray⟩).toOption.isNone
  r.check "Recheck.Route.badRouteByte" (RouteCert.ofBytes ⟨(certMagic ++ [certVersion, 4] ++ putCert {}).toArray⟩).toOption.isNone
  r.check "Recheck.Route.trailingByte" (RouteCert.ofBytes ⟨(certMagic ++ [certVersion, 0] ++ putCert {} ++ [0]).toArray⟩).toOption.isNone
  r.check "Recheck.Route.truncated" (RouteCert.ofBytes ⟨(RouteCert.toBytes (.plain {})).data.pop⟩).toOption.isNone
  r.check "Recheck.Route.empty" (RouteCert.ofBytes ByteArray.empty).toOption.isNone
  r.check "Recheck.Route.nonCanonicalOrder" <|
    let ann : Src.Relevance.Ann :=
      { consts := Src.NatMap.ofList [(1, { result := .rel, params := [] }), (2, { result := .type, params := [] })] }
    let canonical := (RouteCert.toBytes (.plain { relevance := ann })).data.toList
    let swapped := certMagic ++ [certVersion, 0] ++ putTable {} ++
      putList putConstRel ann.consts.toList.reverse ++ putList putCtorRel [] ++
      putList (putPair putTermKey (putList putAnnTag)) [] ++ putMid {} ++ putList putOutput [] ++
      putList putFrame [] ++ putList putNats [] ++ putBool false
    swapped != canonical && (getCert (swapped.drop 6)).isSome &&
      (RouteCert.ofBytes ⟨swapped.toArray⟩).toOption.isNone &&
      (RouteCert.ofBytes ⟨canonical.toArray⟩).toOption.isSome
  r.check "Recheck.Route.ofBytesAtMismatch" (RouteCert.ofBytesAt .rc (RouteCert.toBytes (.plain {}))).toOption.isNone
  r.check "Recheck.Route.ofBytesAtMatch" (RouteCert.ofBytesAt .plain (RouteCert.toBytes (.plain {}))).toOption.isSome

end RecheckRouteGuards

/-! ## 19. `IxCC.Rt.Rc.Array.Procs` (1 check) -/

namespace RtRcArrayProcsGuards

open IxCC.Rt.Rc.Array

def run (r : Runner) : IO Unit := do
  r.check "Rt.Rc.Array.Procs.wellFormed" (arrayProgram fnEmptyCapBoxed).splitCriticalEdges.wellFormed

end RtRcArrayProcsGuards

/-! ## 20. `IxCC.Src.AutoHints` (9 checks) -/

namespace SrcAutoHintsGuards

open IxCC IxCC.Ixon IxCC.Src.AutoHints

private def testAddr0 : Ixon.Address := Ixon.Address.replicate 1

private def testEnv (metaBytes : ByteArray) : V3.Env :=
  { consts := (Src.AddrMap.empty : Src.AddrMap ByteArray).insert testAddr0 ByteArray.empty
    metadata := metaBytes }

private def mkTestMeta (nameIdx constRank : UInt8) (tail : ByteArray := .empty) : ByteArray :=
  ByteArray.mk #[1] ++ (Ixon.Address.replicate 0).hash ++
  ByteArray.mk #[1] ++ (Ixon.Address.replicate 0).hash ++
  ByteArray.mk #[1, 0x66] ++
  ByteArray.mk #[1, nameIdx, constRank, 0, 0] ++
  tail

def run (r : Runner) : IO Unit := do
  r.check "Src.AutoHints.emptyMeta" <|
    match extractNamedMap (testEnv .empty) with | .ok m => m.isEmpty | .error _ => false
  r.check "Src.AutoHints.validS4S5" <|
    match extractNamedMap (testEnv (mkTestMeta 0 0)) with
    | .ok m => m["f"]? == some testAddr0 | .error _ => false
  r.check "Src.AutoHints.validS6" <|
    match extractNamedMap (testEnv (mkTestMeta 0 0 (ByteArray.mk #[0]))) with
    | .ok m => m["f"]? == some testAddr0 | .error _ => false
  r.check "Src.AutoHints.validS7" <|
    match extractNamedMap (testEnv (mkTestMeta 0 0 (ByteArray.mk #[0, 0xE8, 0x10, 2, 0xAA, 0xBB]))) with
    | .ok m => m["f"]? == some testAddr0 | .error _ => false
  r.check "Src.AutoHints.oobNameIdx" (!(extractNamedMap (testEnv (mkTestMeta 1 0))).isOk)
  r.check "Src.AutoHints.oobConstRank" (!(extractNamedMap (testEnv (mkTestMeta 0 1))).isOk)
  r.check "Src.AutoHints.truncS6" (!(extractNamedMap (testEnv (mkTestMeta 0 0 (ByteArray.mk #[1, 0xFF])))).isOk)
  r.check "Src.AutoHints.trailingNonS7" (!(extractNamedMap (testEnv (mkTestMeta 0 0 (ByteArray.mk #[0, 0xFF])))).isOk)
  r.check "Src.AutoHints.trailingAfterS7" (!(extractNamedMap (testEnv (mkTestMeta 0 0 (ByteArray.mk #[0, 0xE8, 0x10, 1, 0xAA, 0xBB])))).isOk)

end SrcAutoHintsGuards

/-! ## 21. `IxCC.Src.Pinned` (15 checks) -/

namespace SrcPinnedGuards

open IxCC.Src IxCC.Src.Pinned

def run (r : Runner) : IO Unit := do
  r.check "Src.Pinned.primAddrs" <|
    PrimOp.all.all fun op => (Pins.fixed.prim? op).map addrOfNat == some (primAddr op)
  r.check "Src.Pinned.knownAddrs" <|
    [Pins.fixed.nat, Pins.fixed.natZero, Pins.fixed.natSucc, Pins.fixed.natRec,
      Pins.fixed.bool, Pins.fixed.boolTrue, Pins.fixed.boolFalse, Pins.fixed.eq,
      Pins.fixed.decIsFalse, Pins.fixed.decIsTrue] ==
    ["Nat", "Nat.zero", "Nat.succ", "Nat.rec", "Bool", "Bool.true", "Bool.false", "Eq",
      "Decidable.isFalse", "Decidable.isTrue"].map (some ∘ addrNat ∘ constAddr)
  r.check "Src.Pinned.lazyPins" (lazyRows.map (fun (_, hex, arity) => (addrNat (addr hex), arity)) == lazyPins)
  r.check "Src.Pinned.lazyPinsV437" (lazyRowsV437.map (fun (_, hex, arity) => (addrNat (addr hex), arity)) == lazyPinsV437)
  r.check "Src.Pinned.lazyPinsV437B2M16" (lazyRowsV437B2M16.map (fun (_, hex, arity) => (addrNat (addr hex), arity)) == lazyPinsV437B2M16)
  r.check "Src.Pinned.opaqueByValue" (opaqueByValueRows.map (addrNat ∘ addr ∘ (·.2)) == Pins.fixed.opaqueByValue)
  r.check "Src.Pinned.stdAxioms" (stdAxiomRows.map (addrNat ∘ addr ∘ (·.2)) == Pins.fixed.stdAxioms)
  r.check "Src.Pinned.wordTypes" (Pins.fixed.wordTypes == Width.all.filterMap fun w => (wordPinOf "word-type" w.name).map (w, ·))
  r.check "Src.Pinned.wordCtors" (Pins.fixed.wordCtors ==
    Width.all.filterMap fun w => (wordPinOf "word-ctor" s!"{w.name}.ofBitVec").map (w, ·))
  r.check "Src.Pinned.wordParts" ([Pins.fixed.bitVecOfFin, Pins.fixed.finMk, Pins.fixed.natLe] ==
    ["BitVec.ofFin", "Fin.mk", "Nat.le"].map (wordPinOf "word-part"))
  r.check "Src.Pinned.wordOps" (Pins.fixed.wordOps == Width.all.flatMap fun w => (WordOp.primitives w).filterMap fun op =>
    (wordPinOf "word" (op.leanName w)).map ((w, op), ·))
  r.check "Src.Pinned.wordCounts" (Pins.fixed.wordOps.length == 68 && wordTableRows.length == 79)
  r.check "Src.Pinned.primRoundtrip" (PrimOp.all.all fun op => (Pins.fixed.prim? op).map (addrNat ∘ addrOfNat) == Pins.fixed.prim? op)
  r.check "Src.Pinned.compilerTrustRoles" (compilerTrustRoles.all (fun (_, r) => r.isCompilerTrust))
  r.check "Src.Pinned.compilerTrustRolesExact" (Ix.Kernel.Role.all.filter (·.isCompilerTrust) == compilerTrustRoles.map (·.2))
  r.check "Src.Pinned.inertAxiomRoles" (inertAxiomRoles.all (fun (_, r) => r == .sorryAx || r.isCompilerTrustAxiom))

end SrcPinnedGuards

/-- Run all 214 migrated production `#guard` checks. -/
def runChecks : IO (Nat × Nat) := do
  let r ← Runner.new "ProdGuards"
  ArrayUniqGuards.run r
  CliGuards.run r
  CellsGroundedGuards.run r
  GroundArrayCheckGuards.run r
  IxIREncodingGuards.run r
  IxonAddressGuards.run r
  IxonUnivGuards.run r
  IxonUsesGuards.run r
  CellsCertFileGuards.run r
  CodecCertGuards.run r
  CodecCertFileGuards.run r
  CodecFrameGuards.run r
  CodecHintsGuards.run r
  CodecOwnGuards.run r
  CodecPrimGuards.run r
  RcCertFileGuards.run r
  OptReplayCoreGuards.run r
  RecheckRouteGuards.run r
  RtRcArrayProcsGuards.run r
  SrcAutoHintsGuards.run r
  SrcPinnedGuards.run r
  r.finish

end IxCCTests.ProdGuards
