import IxCC.Cli

/-! # Certified Counted-Cells CLI Option Parsing & Dispatch Tests (`CellsCliTests`)

Self-contained `#guard` tests exercising:
1. `Cli.parse` for certified `--nat-cells` `compile`, `check-cert`, and `verify-exe` invocations:
   - benchmark-compatible `--nat-cells --replay-only` (`-o`, `--exe --no-embed-cert`),
   - `--grounded`/`--certified` Mode `0x03` (`--exe` with `--embed-cert`, `--no-opt`, `--isa v3`),
   - `verify-exe --nat-cells` without `--closure` (self-contained Mode `0x03`), with
     `--expect-target`/`--expect-env`/`--isa`/`--stats`, and legacy `--closure`/`--cert`.
2. Fail-closed option refusals (grounded without `--exe` or with `--no-embed-cert`, `--shape-only`,
   `--machine`, `--stdin` without `--exe` on `compile`, `--rc off`, `--cert-mode`, `check-cert`
   without `--cert`, `verify-exe --nat-cells --cert` without `--closure` or with `--expect-target`,
   and unchanged standard `verify-exe` validation).
3. Pure `cellsRouteOf?` + Mode `0x03` `CellsGroundedPayload.stripHeader?` dispatch, trailer
   round-trip, tamper rejection, and `CellsAsserts` certified compile-path enforcement. -/

set_option autoImplicit false

namespace IxCCTests.Cli.CellsCliTests

open IxCC IxCC.Cli IxCC.Src IxCC.Recheck IxCC.Recheck.RcReplay IxCC.Exe.Cert

private def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

private def isErr {ε α : Type} : Except ε α → Bool
  | .ok _ => false
  | .error _ => true

private def isErrSaying {α : Type} (needle : String) : Except String α → Bool
  | .ok _ => false
  | .error msg => (msg.splitOn needle).length > 1

private def parseCheck (args : List String) (pred : Options → Bool) : Bool :=
  match Cli.parse args with
  | .ok o => pred o
  | .error _ => false

private def zeroAddr64 : String :=
  "0000000000000000000000000000000000000000000000000000000000000000"

/-! ## Option parsing & validation guards -/

-- Benchmark-compatible bare `--nat-cells --replay-only` (object & `--no-embed-cert` exe).
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "-o", "foo.o"]
  fun o => o.opt && !o.embedCert

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--exe", "foo", "--no-embed-cert"]
  fun o => o.opt && !o.embedCert && o.noEmbedCert

-- Certified `--nat-cells` replay-only: `--no-opt`, `--emit-cert`, `--embed-cert`, `--cert`.
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--no-opt", "-o", "foo.o"]
  fun o => !o.opt

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--emit-cert", "foo.cert", "--exe", "foo"]
  fun o => o.embedCert && o.emitCert == some "foo.cert" && o.exe == some "foo"

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--cert", "foo.cert", "--exe", "foo"]
  fun o => o.embedCert && o.cert == some "foo.cert"

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--isa", "modern", "--exe", "foo"]
  fun o => o.embedCert && o.isa == some .modern

-- Grounded Mode `0x03` `--nat-cells` (`--exe` with `--embed-cert`, default or `--grounded`).
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--exe", "foo"]
  fun o => o.effectiveCertLevel == .grounded && o.embedCert

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--grounded", "--exe", "foo"]
  fun o => o.effectiveCertLevel == .grounded && o.embedCert

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--certified", "--no-opt", "--isa", "modern", "--exe", "foo"]
  fun o => o.effectiveCertLevel == .grounded && !o.opt &&
    o.isa == some .modern && o.embedCert

-- Grounded and replay-only `--nat-cells --stdin` (`compile --exe` and `check-cert`).
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--exe", "foo", "--stdin"]
  fun o => o.stdin && o.effectiveCertLevel == .grounded && o.embedCert

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--no-opt", "--exe", "foo", "--stdin"]
  fun o => o.stdin && !o.opt && o.effectiveCertLevel == .grounded && o.embedCert

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--stdin", "--exe", "foo"]
  fun o => o.stdin && o.effectiveCertLevel == .replayOnly && o.embedCert

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--stdin", "--exe", "foo", "--no-embed-cert"]
  fun o => o.stdin && o.effectiveCertLevel == .replayOnly && !o.embedCert

#guard parseCheck
  ["check-cert", "foo.ixe", "--nat-cells", "--stdin", "--cert", "foo.cert"]
  fun o => o.stdin && o.command == "check-cert" && o.cert == some "foo.cert"

-- `check-cert --nat-cells --cert`.
#guard parseCheck
  ["check-cert", "foo.ixe", "--nat-cells", "--cert", "foo.cert"]
  fun o => o.command == "check-cert" && o.cert == some "foo.cert"

-- `verify-exe --nat-cells` (Mode `0x03` self-contained without `--closure`, and legacy).
#guard parseCheck
  ["verify-exe", "foo", "--nat-cells"]
  fun o => o.command == "verify-exe" && o.verifyExe == some "foo" &&
    o.closure.isNone && o.cert.isNone

#guard parseCheck
  ["verify-exe", "foo", "--nat-cells", "--grounded", "--expect-target", zeroAddr64,
    "--expect-env", zeroAddr64, "--isa", "modern", "--stats"]
  fun o => o.closure.isNone && o.effectiveCertLevel == .grounded &&
    o.expectTarget.isSome && o.expectEnv.isSome && o.isa == some .modern && o.stats

#guard parseCheck
  ["verify-exe", "foo", "--nat-cells", "--closure", "foo.ixe"]
  fun o => o.command == "verify-exe" && o.verifyExe == some "foo" &&
    o.closure == some "foo.ixe" && o.cert.isNone

#guard parseCheck
  ["verify-exe", "foo", "--nat-cells", "--replay-only", "--closure", "foo.ixe"]
  fun o => o.command == "verify-exe" && o.verifyExe == some "foo" &&
    o.closure == some "foo.ixe" && o.cert.isNone && o.effectiveCertLevel == .replayOnly

#guard parseCheck
  ["verify-exe", "foo", "--nat-cells", "--replay-only", "--closure", "foo.ixe", "--cert", "foo.cert",
    "--root", "main", "--stack", "65536", "--region", "1048576", "--isa", "avx512"]
  fun o => o.cert == some "foo.cert" && o.roots == ["main"] &&
    o.effectiveCertLevel == .replayOnly &&
    o.layout.stack == 65536 && o.layout.region == 1048576 && o.isa == some .avx512

-- Grounded direct-object `--nat-cells -o` (wired to `Compile/CellsDirect.lean`).
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "-o", "foo.o"]
  fun o => o.effectiveCertLevel == .grounded && o.out == some "foo.o" &&
    o.exe.isNone && !o.embedCert

-- Grounded `-o` and `--stdin` without `--nat-cells` on the unified backend.
#guard parseCheck
  ["compile", "foo.ixe", "-o", "foo.o"]
  fun o => o.effectiveCertLevel == .grounded && !o.embedCert
#guard parseCheck
  ["compile", "foo.ixe", "--stdin", "--exe", "foo"]
  fun o => o.stdin && o.effectiveCertLevel == .grounded && o.embedCert

-- Fail-closed refusals.
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--grounded", "--exe", "foo", "--no-embed-cert"])
-- `--isa avx512 --exe` is now admitted via Mode `0x04` (`IsaTarget` + `requiredFeatures`).
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--exe", "foo", "--isa", "avx512"]
  fun o => o.isa == some .avx512 && o.embedCert && o.effectiveCertLevel == .grounded
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--exe", "foo", "--embed-cert",
    "--isa", "avx512"]
  fun o => o.isa == some .avx512 && o.embedCert && o.effectiveCertLevel == .replayOnly
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--isa", "avx512", "-o", "foo.o"]
  fun o => o.isa == some .avx512 && !o.embedCert
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--isa", "avx512",
    "--exe", "foo", "--no-embed-cert"]
  fun o => o.isa == some .avx512 && !o.embedCert
#guard isErr (Cli.parse ["compile", "foo.ixe", "--nat-cells", "--shape-only", "-o", "foo.o"])
#guard isErr (Cli.parse ["compile", "foo.ixe", "--nat-cells", "--shape-only", "--exe", "foo"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--machine", "--exe", "foo"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--stdin", "-o", "foo.o"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--stdin", "--machine", "--exe", "foo"])
#guard isErr (Cli.parse
  ["verify-exe", "foo", "--nat-cells", "--stdin"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--rc", "off", "-o", "foo.o"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--cert-mode", "02", "--exe", "foo"])
#guard isErr (Cli.parse ["check-cert", "foo.ixe", "--nat-cells"])
#guard isErrSaying "--replay-only" (Cli.parse
  ["verify-exe", "foo", "--nat-cells", "--cert", "foo.cert"])
#guard isErrSaying "--replay-only" (Cli.parse
  ["verify-exe", "foo", "--nat-cells", "--closure", "foo.ixe", "--cert", "foo.cert"])
#guard isErrSaying "--replay-only" (Cli.parse
  ["verify-exe", "foo", "--nat-cells", "--grounded", "--closure", "foo.ixe", "--cert", "foo.cert"])
#guard isErr (Cli.parse
  ["verify-exe", "foo", "--nat-cells", "--replay-only", "--cert", "foo.cert"])
#guard isErr (Cli.parse
  ["verify-exe", "foo", "--nat-cells", "--replay-only", "--closure", "foo.ixe", "--cert", "foo.cert",
    "--expect-target", zeroAddr64])
#guard isErr (Cli.parse ["verify-exe", "foo", "--nat-cells", "--shape-only"])
-- Standard (non-`--nat-cells`) `verify-exe` still refuses `--cert`.
#guard isErr (Cli.parse ["verify-exe", "foo", "--cert", "foo.cert"])
#guard isOk (Cli.parse ["verify-exe", "foo", "--closure", "foo.ixe"])

/-! ## Pure `cellsRouteOf?`, Mode `0x03` trailer dispatch & `CellsAsserts` checks -/

private def ent (n : Nat) (decl : Decl) : ConstEntry :=
  { ref := .member (Pinned.addrOfNat n) 0, addr := Pinned.addrOfNat n, decl }

private def pin (f : Pins → Option Nat) : Nat := (f Pins.fixed).getD 0

private def natT : Term := .const 0 []
private def boolT : Term := .const 3 []
private def fn1 (r : Term) : Term := .pi {} natT r

private def pIdNat : Src.Program :=
  let consts : List ConstEntry :=
    [ ent (pin (·.nat)) (.induct true 0 0 0 (.sort (.succ .zero)) [1, 2]),
      ent (pin (·.natZero)) (.ctor true 0 0 0 0 0 natT),
      ent (pin (·.natSucc)) (.ctor true 0 0 1 0 1 (fn1 natT)),
      ent (pin (·.bool)) (.induct true 0 0 0 (.sort (.succ .zero)) [4, 5]),
      ent (pin (·.boolFalse)) (.ctor true 0 3 0 0 0 boolT),
      ent (pin (·.boolTrue)) (.ctor true 0 3 1 0 0 boolT),
      ent 3101 (.defn .defn .safe 0 (fn1 natT) (.lam {} natT (.var 0))) ]
  let p0 := { Program.ofConsts consts with known := { pins := Pins.fixed } }
  let p1 := { p0 with known := Pinned.known p0 }
  { p1 with roots := [(p1.addr 6, 6)] }

private def flipLast (bs : ByteArray) : ByteArray :=
  if h : 0 < bs.size then
    bs.set (bs.size - 1) (bs[bs.size - 1] ^^^ 0xFF) (Nat.sub_lt h (Nat.zero_lt_one))
  else bs

/-- Exercises route-dispatch, self-verification, tamper rejection, Mode `0x03` trailer framing
disjointness, and `CellsAsserts` (`DefAsserts.checkCellsArtifact` + `checkCellsWrittenContracts`)
on the certified counted-cells path. -/
def checkCellsCliDispatch : String :=
  let cfg : Config := { names := ["idNat"] }
  match produceOptCells cfg pIdNat [] 1 with
  | .error e => s!"produceOpt:{e.code}:{e.message}"
  | .ok (cert, art) =>
    let certBytes := encodeCellsOpt cert
    if Recheck.Codec.cellsRouteOf? certBytes != some .cellsOpt then "route tag mismatch"
    else if (CellsGroundedPayload.stripHeader? certBytes).isSome then "bare cert matched mode03"
    else
      let asserts : Src.NatMap _root_.Ixon.DefAsserts :=
        Src.NatMap.insert .leaf 6 { alloc := .noAlloc, boundedStack := true }
      let preGcFrames := Lir.Gc.unmapList art.gcMap default cert.cells.base.frames
      match Recheck.DefAsserts.checkCellsArtifact asserts art preGcFrames with
      | .error e => s!"asserts:{e.code}:{e.message}"
      | .ok () =>
        match Recheck.DefAsserts.checkCellsWrittenContracts art.front with
        | .error e => s!"written:{e.code}:{e.message}"
        | .ok () =>
          match buildCellsExe art {} with
          | .error e => s!"buildExe:{e.code}:{e.message}"
          | .ok ⟨_, ce⟩ =>
            let m03Payload : CellsGroundedPayload := {
              isOpt := true
              isaV3 := false
              stack := ({} : X86.Exe.Layout).stack
              region := ({} : X86.Exe.Layout).region
              rootNames := ["idNat"]
              claimBytes := ByteArray.empty
              certBytes
              envBytes := ByteArray.empty
              eqBytes := ByteArray.empty
              shapeBytes := Shape.Codec.encode
                (SrcShape.Produce.produceAll art.src (art.src.roots.map (·.2)))
            }
            match attachCellsGroundedTrailer ce.checked.bytes m03Payload with
            | .error e => s!"attachM03:{e.code}:{e.message}"
            | .ok m03Shipped =>
              match X86.Exe.Cert.extractTrailer m03Shipped with
              | .error e => s!"extractM03:{e.render}"
              | .ok (_, extractedM03) =>
                if !(CellsGroundedPayload.stripHeader? extractedM03).isSome then
                  "mode03 header not recognized"
                else if (Recheck.Codec.cellsRouteOf? extractedM03).isSome then
                  "mode03 matched bare route"
                else
                  match verifyCellsOptExeBytes cfg pIdNat [] 1 [] {} certBytes
                      ce.checked.bytes with
                  | .error e => s!"verifyCore:{e.code}:{e.message}"
                  | .ok _ =>
                    match attachCellsTrailer ce.checked.bytes certBytes with
                    | .error e => s!"attach:{e.code}:{e.message}"
                    | .ok shipped =>
                      match X86.Exe.Cert.extractTrailer shipped with
                      | .error e => s!"extract:{e.render}"
                      | .ok (_, payload) =>
                        if Recheck.Codec.cellsRouteOf? payload != some .cellsOpt then
                          "extracted route mismatch"
                        else
                          match verifyCellsOptTrailedExeBytes cfg pIdNat [] 1 [] {} shipped with
                          | .error e => s!"verifyTrailed:{e.code}:{e.message}"
                          | .ok _ =>
                            match verifyCellsOptTrailedExeBytes cfg pIdNat [] 1 [] {}
                                (flipLast shipped) with
                            | .ok _ => "tampered shipped accepted"
                            | .error _ => ""

#guard checkCellsCliDispatch == ""

/-- Exercises both scalar (`produceAll` / `certOk`) and array-aware (`produceAllT` / `certOkT`)
shape certificates against Mode `0x03` counted-cells shape gates (`isScalarShape` + `certOkT`). -/
def checkCellsShapeDispatch : String :=
  let cfg : Config := { names := ["idNat"] }
  match produceOptCells cfg pIdNat [] 1 with
  | .error e => s!"produceOpt:{e.code}:{e.message}"
  | .ok (_, art) =>
    let scScalar := SrcShape.Produce.produceAll art.src (art.src.roots.map (·.2))
    let scT := SrcShape.Produce.produceAllT art.src (art.src.roots.map (·.2))
    if !SrcShape.certOk art.src scScalar then "scalar certOk failed"
    else if !SrcShape.certOkT art.src scScalar then "scalar certOkT failed"
    else if !SrcShape.certOkT art.src scT then "produceAllT certOkT failed"
    else if !cellsBoolEnumOkB art.src scT then "produceAllT boolEnum failed"
    else if !cellsEntriesShapeOkB art.src scT [] then "produceAllT entriesShape failed"
    else
      match art.src.roots.head? with
      | none => "missing root 0"
      | some (_, rootCId) =>
        match IxCC.Correct.resTy art.src rootCId with
        | none => "missing resTy"
        | some res =>
          if !IxCC.Correct.shapeRootB art.src scT rootCId
              (IxCC.Correct.arityOf art.src rootCId) res then
            "produceAllT shapeRootB failed"
          else ""

#guard checkCellsShapeDispatch == ""

-- Mode `0x03` `isStdin` bit round-trip and `peekCellsGroundedPayload?` detection.
#guard
  let p : CellsGroundedPayload := {
    isOpt := true, isaV3 := false, isStdin := true,
    stack := 65536, region := 1048576, rootNames := ["entry"],
    claimBytes := ByteArray.mk #[1, 2], certBytes := ByteArray.mk #[3],
    envBytes := ByteArray.mk #[4], eqBytes := ByteArray.mk #[5],
    shapeBytes := ByteArray.mk #[6]
  }
  match CellsGroundedPayload.decode p.encode with
  | .ok p' => p' == p && p'.isStdin
  | .error _ => false

-- Frozen canonical Mode `0x03` wire layout (`CellsGroundedPayload`, `isStdin` at field #3,
-- byte index 11): exact byte-level golden roundtrip and mutation rejections.
private def m03GoldenP1 : CellsGroundedPayload := {
  isOpt := true, isaV3 := false, isStdin := true,
  stack := 65536, region := 200, rootNames := ["ab"],
  claimBytes := ByteArray.mk #[0x11, 0x22],
  certBytes := ByteArray.mk #[0x33],
  envBytes := ByteArray.mk #[0x44],
  eqBytes := ByteArray.empty,
  shapeBytes := ByteArray.mk #[0x55]
}

private def m03GoldenBytes1 : List UInt8 :=
  -- Header: "IXCERT\0\3" (8 bytes) ++ modeCellsGrounded (0x03)
  [0x49, 0x58, 0x43, 0x45, 0x52, 0x54, 0x00, 0x03, 0x03] ++
  -- Field #1 isOpt=true, field #2 isaV3=false, field #3 isStdin=true
  [0x01, 0x00, 0x01] ++
  -- Field #4 stack=65536 (LEB128), field #5 region=200 (LEB128)
  [0x80, 0x80, 0x04, 0xC8, 0x01] ++
  -- Field #6 rootNames=["ab"]
  [0x01, 0x02, 0x61, 0x62] ++
  -- Fields #7..#11 claimBytes, certBytes, envBytes, eqBytes, shapeBytes
  [0x02, 0x11, 0x22, 0x01, 0x33, 0x01, 0x44, 0x00, 0x01, 0x55]

private def m03GoldenP2 : CellsGroundedPayload := {
  isOpt := false, isaV3 := true, isStdin := false,
  stack := 0, region := 1, rootNames := [],
  claimBytes := ByteArray.empty, certBytes := ByteArray.empty,
  envBytes := ByteArray.empty, eqBytes := ByteArray.empty,
  shapeBytes := ByteArray.empty
}

private def m03GoldenBytes2 : List UInt8 :=
  [0x49, 0x58, 0x43, 0x45, 0x52, 0x54, 0x00, 0x03, 0x03,
   0x00, 0x01, 0x00,
   0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def bytesOfList (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def setByteAt (xs : List UInt8) (i : Nat) (v : UInt8) : List UInt8 :=
  xs.set i v

private def dropByteAt (xs : List UInt8) (i : Nat) : List UInt8 :=
  xs.take i ++ xs.drop (i + 1)

#guard m03GoldenP1.encode.data.toList == m03GoldenBytes1
#guard match CellsGroundedPayload.decode (bytesOfList m03GoldenBytes1) with
  | .ok p => p == m03GoldenP1 && p.isOpt && !p.isaV3 && p.isStdin
  | .error _ => false
#guard m03GoldenP2.encode.data.toList == m03GoldenBytes2
#guard match CellsGroundedPayload.decode (bytesOfList m03GoldenBytes2) with
  | .ok p => p == m03GoldenP2 && !p.isOpt && p.isaV3 && !p.isStdin
  | .error _ => false
-- Wrong magic / mode bytes
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 0 0x48)))
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 7 0x02)))
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 8 0x01)))
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 8 0x02)))
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 8 0x04)))
-- Non-boolean tags in fields #1..#3
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 9 0x02)))
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 10 0x02)))
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 11 0x02)))
-- Legacy layout omitting field #3 (`isStdin` at byte index 11)
#guard isErr (CellsGroundedPayload.decode (bytesOfList (dropByteAt m03GoldenBytes1 11)))
-- Non-shortest LEB128 for `stack` (65536 encoded with trailing 0x00)
#guard isErr (CellsGroundedPayload.decode (bytesOfList
  (m03GoldenBytes1.take 12 ++ [0x80, 0x80, 0x84, 0x00] ++ m03GoldenBytes1.drop 15)))
-- Truncation and trailing byte
#guard isErr (CellsGroundedPayload.decode (bytesOfList m03GoldenBytes1.dropLast))
#guard isErr (CellsGroundedPayload.decode (bytesOfList (m03GoldenBytes1 ++ [0x00])))
-- Invalid UTF-8 byte in `rootNames`
#guard isErr (CellsGroundedPayload.decode (bytesOfList (setByteAt m03GoldenBytes1 19 0xFF)))

/-! ## Mode `0x04` (`IsaTarget` + `requiredFeatures`) CLI, Golden & Smuggled-`PT_LOAD` Tests -/

-- `--isa avx512 --exe --embed-cert` is now admitted via Mode `0x04`.
#guard parseCheck ["compile", "a.ixe", "--isa", "avx512", "--exe", "a.exe"]
  fun o => o.isa == some .avx512 && o.embedCert && o.effectiveCertLevel == .grounded

-- Frozen canonical Mode `0x04` wire layout (`isaTarget` at byte 10, `requiredFeatures` LE at 11..14,
-- `isStdin` at byte 15).
private def m04GoldenP1 : CellsGroundedPayloadV4 := {
  isOpt := true, isaTarget := .avx512, requiredFeatures := 0x00123456, isStdin := true,
  stack := 65536, region := 200, rootNames := ["ab"],
  claimBytes := ByteArray.mk #[0x11, 0x22],
  certBytes := ByteArray.mk #[0x33],
  envBytes := ByteArray.mk #[0x44],
  eqBytes := ByteArray.empty,
  shapeBytes := ByteArray.mk #[0x55]
}

private def m04GoldenBytes1 : List UInt8 :=
  -- Header: "IXCERT\0\3" (8 bytes) ++ modeCellsGroundedV4 (0x04)
  [0x49, 0x58, 0x43, 0x45, 0x52, 0x54, 0x00, 0x03, 0x04] ++
  -- Field #1 isOpt=true, #2 isaTarget=.avx512 (0x02), #3 requiredFeatures LE 0x00123456, #4 isStdin=true
  [0x01, 0x02, 0x56, 0x34, 0x12, 0x00, 0x01] ++
  -- Field #5 stack=65536 (LEB128), #6 region=200 (LEB128)
  [0x80, 0x80, 0x04, 0xC8, 0x01] ++
  -- Field #7 rootNames=["ab"]
  [0x01, 0x02, 0x61, 0x62] ++
  -- Fields #8..#12 claimBytes, certBytes, envBytes, eqBytes, shapeBytes
  [0x02, 0x11, 0x22, 0x01, 0x33, 0x01, 0x44, 0x00, 0x01, 0x55]

#guard m04GoldenP1.encode.data.toList == m04GoldenBytes1
#guard match CellsGroundedPayloadV4.decode (bytesOfList m04GoldenBytes1) with
  | .ok p => p == m04GoldenP1 && p.isaTarget == .avx512 && p.requiredFeatures == 0x00123456 && p.isStdin
  | .error _ => false
-- Mode `0x03` and `0x04` headers are strictly disjoint.
#guard (CellsGroundedPayload.stripHeader? (bytesOfList m04GoldenBytes1)).isNone
#guard (CellsGroundedPayloadV4.stripHeader? (bytesOfList m03GoldenBytes1)).isNone
#guard isErr (CellsGroundedPayloadV4.decode (bytesOfList m03GoldenBytes1))
-- Out-of-range `isaTarget` tag (`0x03`) rejected.
#guard isErr (CellsGroundedPayloadV4.decode (bytesOfList (setByteAt m04GoldenBytes1 10 0x03)))
-- Non-boolean `isStdin` rejected.
#guard isErr (CellsGroundedPayloadV4.decode (bytesOfList (setByteAt m04GoldenBytes1 15 0x02)))
-- Truncation and trailing byte rejected.
#guard isErr (CellsGroundedPayloadV4.decode (bytesOfList m04GoldenBytes1.dropLast))
#guard isErr (CellsGroundedPayloadV4.decode (bytesOfList (m04GoldenBytes1 ++ [0x00])))

/-- Verify `extractTrailerStrict` accepts a legitimate Mode `0x04` trailed executable and
rejects one whose extra `PT_LOAD` header is tampered into a smuggled file-backed/RWX segment. -/
def checkExtractTrailerStrictRejectsSmuggledPtLoad : String :=
  let cfg : Config := { names := ["idNat"] }
  match produceOptCells cfg pIdNat [] 1 with
  | .error e => s!"produceOpt:{e.code}:{e.message}"
  | .ok (_, art) =>
    match buildCellsExe art {} with
    | .error e => s!"buildExe:{e.code}:{e.message}"
    | .ok ⟨_, ce⟩ =>
      let m04Payload : CellsGroundedPayloadV4 := {
        isOpt := true, isaTarget := .avx512, requiredFeatures := 0, isStdin := false,
        stack := ({} : X86.Exe.Layout).stack, region := ({} : X86.Exe.Layout).region,
        rootNames := ["idNat"], claimBytes := ByteArray.empty, certBytes := ByteArray.empty,
        envBytes := ByteArray.empty, eqBytes := ByteArray.empty, shapeBytes := ByteArray.empty
      }
      match attachCellsGroundedTrailerV4 ce.checked.bytes m04Payload with
      | .error e => s!"attachM04:{e.code}:{e.message}"
      | .ok m04Shipped =>
        match extractTrailerStrict m04Shipped with
        | .error e => s!"extractTrailerStrict rejected valid ELF: {e.render}"
        | .ok _ =>
          -- Mutate PT_LOAD[1] (offset 64 + 56 = 120) flags byte (+4 = 124) from PF_R|PF_W (6) to RWX (7).
          let rwxBytes := m04Shipped.set! 124 7
          match extractTrailerStrict rwxBytes with
          | .ok _ => "extractTrailerStrict accepted smuggled RWX PT_LOAD"
          | .error _ =>
            -- Mutate PT_LOAD[1] p_filesz byte (+32 = 152) from 0 to 16 (smuggled file-backed PT_LOAD).
            let fileBacked := m04Shipped.set! 152 16
            match extractTrailerStrict fileBacked with
            | .ok _ => "extractTrailerStrict accepted smuggled file-backed PT_LOAD"
            | .error _ => ""

#guard checkExtractTrailerStrictRejectsSmuggledPtLoad == ""

end IxCCTests.Cli.CellsCliTests
