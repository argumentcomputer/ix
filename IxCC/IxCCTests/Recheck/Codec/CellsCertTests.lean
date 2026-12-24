import IxCC.Recheck.Rc.CellsProduce
import IxCC.Exe.Cert.CellsCheck

/-! # Counted-Cells Binary Certificate Codec & Standalone ELF Verifier Tests

Self-contained `#guard` tests (zero `native_decide`, zero external fixtures) exercising:
1. `produceCells` → `encodeCells` → `decodeCells` → `buildCellsExeBytes` → `verifyCellsExeBytes`
   and `attachCellsTrailer` → `verifyCellsTrailedExeBytes` (for both `E = []` and attached
   `NatLib.Entry` programs).
2. `produceOptCells` → `encodeCellsOpt` → `decodeCellsOpt` → `buildCellsExeBytes` →
   `verifyCellsOptExeBytes` and `attachCellsTrailer` → `verifyCellsOptTrailedExeBytes`.
3. Fail-closed tampered-byte rejections: flipped core ELF byte (`exe.mismatch`), flipped
   certificate byte (`cert.parse`), cross-route mismatch (`cert.parse`), and flipped trailer byte
   (`exe.trailer`). -/

set_option autoImplicit false

namespace IxCCTests.Recheck.Codec.CellsCertTests

open IxCC IxCC.Src IxCC.Recheck IxCC.Recheck.RcReplay IxCC.Exe.Cert

private def ent (n : Nat) (decl : Decl) : ConstEntry :=
  { ref := .member (Pinned.addrOfNat n) 0, addr := Pinned.addrOfNat n, decl }

private def pin (f : Pins → Option Nat) : Nat := (f Pins.fixed).getD 0
private def primPin (o : PrimOp) : Nat := (Pins.fixed.prim? o).getD 0

private def natC : CId := 0
private def zeroC : CId := 1
private def succC : CId := 2
private def boolC : CId := 3
private def falseC : CId := 4
private def trueC : CId := 5
private def addC : CId := 6

private def natT : Term := .const natC []
private def boolT : Term := .const boolC []
private def fn1 (r : Term) : Term := .pi {} natT r
private def fn2 (r : Term) : Term := .pi {} natT (.pi {} natT r)
private def ap (f a : Term) : Term := .app f a .strict .rel
private def ap2 (f a b : Term) : Term := ap (ap f a) b

private def baseConsts : List ConstEntry :=
  [ ent (pin (·.nat)) (.induct true 0 0 0 (.sort (.succ .zero)) [zeroC, succC]),
    ent (pin (·.natZero)) (.ctor true 0 natC 0 0 0 natT),
    ent (pin (·.natSucc)) (.ctor true 0 natC 1 0 1 (fn1 natT)),
    ent (pin (·.bool)) (.induct true 0 0 0 (.sort (.succ .zero)) [falseC, trueC]),
    ent (pin (·.boolFalse)) (.ctor true 0 boolC 0 0 0 boolT),
    ent (pin (·.boolTrue)) (.ctor true 0 boolC 1 0 0 boolT),
    ent (primPin .add) (.defn .defn .safe 0 (fn2 natT) (.lam {} natT (.lam {} natT (.var 1)))) ]

private def mkProg (extra : List ConstEntry) (roots : List CId) : Src.Program :=
  let p0 := { Program.ofConsts (baseConsts ++ extra) with known := { pins := Pins.fixed } }
  let p1 := { p0 with known := Pinned.known p0 }
  { p1 with roots := roots.map fun c => (p1.addr c, c) }

private def idNatC : CId := 7
private def pIdNat : Src.Program :=
  mkProg [ent 3001 (.defn .defn .safe 0 (fn1 natT) (.lam {} natT (.var 0)))] [idNatC]

private def addPairC : CId := 7
private def addEntryC : CId := 8
private def addLibEntries : List NatLib.Entry :=
  [{ op := .natAdd, entry := addEntryC, thm := 0 }]

private def pAddWithLib : Src.Program :=
  NatLib.attach
    (mkProg
      [ ent 3003 (.defn .defn .safe 0 (fn2 natT)
          (.lam {} natT (.lam {} natT (ap2 (.const addC []) (.var 1) (.var 0))))),
        ent 3004 (.defn .defn .safe 0 (fn2 natT)
          (.lam {} natT (.lam {} natT (.var 1)))) ]
      [addPairC])
    addLibEntries

private def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  if h : i < bs.size then
    bs.set i (bs[i] ^^^ 0xFF) h
  else bs

/-- Round-trip test for unoptimized `produceCells → encodeCells → verifyCellsExeBytes` and
`attachCellsTrailer → verifyCellsTrailedExeBytes`, plus tampered-byte refusals. -/
def checkUnoptCodecAndExe (cfg : Config) (P : Src.Program) (E : List NatLib.Entry)
    (nUser : Nat) : String :=
  match produceCells cfg P E nUser with
  | .error e => s!"produce:{e.code}:{e.message}"
  | .ok (cert, art) =>
    let certBytes := encodeCells cert
    match decodeCells certBytes with
    | .error e => s!"decode:{e.code}:{e.message}"
    | .ok cert' =>
      if encodeCells cert' != certBytes then "canonical bytes mismatch"
      else
        match buildCellsExeBytes art {} with
        | .error e => s!"exe:{e.code}:{e.message}"
        | .ok exeBytes =>
          match verifyCellsExeBytes cfg P E nUser [] {} certBytes exeBytes with
          | .error e => s!"verify:{e.code}:{e.message}"
          | .ok _ =>
            let badExe := flipByte exeBytes (exeBytes.size - 1)
            match verifyCellsExeBytes cfg P E nUser [] {} certBytes badExe with
            | .ok _ => "tampered exe unexpectedly accepted"
            | .error e1 =>
              if e1.code != "exe.mismatch" then s!"bad exe code:{e1.code}"
              else
                let badCert := flipByte certBytes 0
                match verifyCellsExeBytes cfg P E nUser [] {} badCert exeBytes with
                | .ok _ => "tampered cert unexpectedly accepted"
                | .error e2 =>
                  if e2.code != "cert.parse" then s!"bad cert code:{e2.code}"
                  else
                    match attachCellsTrailer exeBytes certBytes with
                    | .error e => s!"attach:{e.code}:{e.message}"
                    | .ok img =>
                      match verifyCellsTrailedExeBytes cfg P E nUser [] {} img with
                      | .error e => s!"verifyTrailed:{e.code}:{e.message}"
                      | .ok _ =>
                        let badImg := flipByte img (img.size - 1)
                        match verifyCellsTrailedExeBytes cfg P E nUser [] {} badImg with
                        | .ok _ => "tampered trailed image unexpectedly accepted"
                        | .error e3 =>
                          if e3.code != "exe.trailer" then s!"bad trailer code:{e3.code}"
                          else ""

/-- Round-trip test for optimized `produceOptCells → encodeCellsOpt → verifyCellsOptExeBytes` and
`attachCellsTrailer → verifyCellsOptTrailedExeBytes`, plus tampered-byte refusals. -/
def checkOptCodecAndExe (cfg : Config) (P : Src.Program) (E : List NatLib.Entry)
    (nUser : Nat) : String :=
  match produceOptCells cfg P E nUser with
  | .error e => s!"produceOpt:{e.code}:{e.message}"
  | .ok (cert, art) =>
    let certBytes := encodeCellsOpt cert
    match decodeCellsOpt certBytes with
    | .error e => s!"decodeOpt:{e.code}:{e.message}"
    | .ok cert' =>
      if encodeCellsOpt cert' != certBytes then "opt canonical bytes mismatch"
      else
        match buildCellsExeBytes art {} with
        | .error e => s!"exeOpt:{e.code}:{e.message}"
        | .ok exeBytes =>
          match verifyCellsOptExeBytes cfg P E nUser [] {} certBytes exeBytes with
          | .error e => s!"verifyOpt:{e.code}:{e.message}"
          | .ok _ =>
            let badExe := flipByte exeBytes (exeBytes.size - 1)
            match verifyCellsOptExeBytes cfg P E nUser [] {} certBytes badExe with
            | .ok _ => "tampered opt exe unexpectedly accepted"
            | .error e1 =>
              if e1.code != "exe.mismatch" then s!"bad opt exe code:{e1.code}"
              else
                match verifyCellsExeBytes cfg P E nUser [] {} certBytes exeBytes with
                | .ok _ => "cellsOpt cert accepted by unopt verifier"
                | .error e2 =>
                  if e2.code != "cert.parse" then s!"wrong route code:{e2.code}"
                  else
                    match attachCellsTrailer exeBytes certBytes with
                    | .error e => s!"attachOpt:{e.code}:{e.message}"
                    | .ok img =>
                      match verifyCellsOptTrailedExeBytes cfg P E nUser [] {} img with
                      | .error e => s!"verifyOptTrailed:{e.code}:{e.message}"
                      | .ok _ =>
                        let badImg := flipByte img (img.size - 1)
                        match verifyCellsOptTrailedExeBytes cfg P E nUser [] {} badImg with
                        | .ok _ => "tampered opt trailed image unexpectedly accepted"
                        | .error e3 =>
                          if e3.code != "exe.trailer" then s!"bad opt trailer code:{e3.code}"
                          else ""

#guard checkUnoptCodecAndExe { names := ["idNat"] } pIdNat [] 1 == ""
#guard checkOptCodecAndExe { names := ["idNat"] } pIdNat [] 1 == ""
#guard checkUnoptCodecAndExe { names := ["addPair"] } pAddWithLib addLibEntries 1 == ""
#guard checkOptCodecAndExe { names := ["addPair"] } pAddWithLib addLibEntries 1 == ""

end IxCCTests.Recheck.Codec.CellsCertTests
