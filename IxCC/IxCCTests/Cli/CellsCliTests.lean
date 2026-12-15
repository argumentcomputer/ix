import IxCC.Cli

/-! # Certified Counted-Cells CLI Option Parsing & Dispatch Tests (`CellsCliTests`)

Self-contained `#guard` tests exercising:
1. `Cli.parse` for certified `--nat-cells` `compile`, `check-cert`, and `verify-exe` invocations
   (including `--emit-cert`, `--cert`, `--embed-cert`/`--no-embed-cert`, `--no-opt`, `--isa v3`,
   and `Options.defaultPath = false` under `--nat-cells --no-opt`).
2. Fail-closed option refusals (grounded/shape-only without `--replay-only`, `--machine`,
   `--stdin`, `--rc off`, `--cert-mode`, `check-cert` without `--cert`, `verify-exe --nat-cells`
   without `--closure`, and unchanged standard `verify-exe` validation).
3. Pure `cellsRouteOf?` dispatch + `produceOptCells` / `attachCellsTrailer` /
   `verifyCellsOptTrailedExeBytes` / `verifyCellsOptExeBytes` round-trip and tamper rejection. -/

set_option autoImplicit false

namespace IxCCTests.Cli.CellsCliTests

open IxCC IxCC.Cli IxCC.Src IxCC.Recheck IxCC.Recheck.RcReplay IxCC.Exe.Cert

private def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

private def isErr {ε α : Type} : Except ε α → Bool
  | .ok _ => false
  | .error _ => true

private def parseCheck (args : List String) (pred : Options → Bool) : Bool :=
  match Cli.parse args with
  | .ok o => pred o
  | .error _ => false

/-! ## Option parsing & validation guards -/

-- Benchmark-compatible bare `--nat-cells --replay-only` (object & `--no-embed-cert` exe).
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "-o", "foo.o"]
  fun o => o.natCells && o.opt && !o.embedCert && !o.defaultPath

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--exe", "foo", "--no-embed-cert"]
  fun o => o.natCells && o.opt && !o.embedCert && o.noEmbedCert && !o.defaultPath

-- Certified `--nat-cells`: `--no-opt`, `--emit-cert`, `--embed-cert`, `--cert`, `--isa v3`.
#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--no-opt", "-o", "foo.o"]
  fun o => o.natCells && !o.opt && !o.defaultPath

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--emit-cert", "foo.cert", "--exe", "foo"]
  fun o => o.natCells && o.embedCert && o.emitCert == some "foo.cert" && o.exe == some "foo"

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--cert", "foo.cert", "--exe", "foo"]
  fun o => o.natCells && o.embedCert && o.cert == some "foo.cert"

#guard parseCheck
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--isa", "v3", "--exe", "foo"]
  fun o => o.natCells && o.embedCert && o.isa == some .v3

-- `check-cert --nat-cells --cert`.
#guard parseCheck
  ["check-cert", "foo.ixe", "--nat-cells", "--cert", "foo.cert"]
  fun o => o.natCells && o.command == "check-cert" && o.cert == some "foo.cert"

-- `verify-exe --nat-cells` (trailed and bare-core `--cert`).
#guard parseCheck
  ["verify-exe", "foo", "--nat-cells", "--closure", "foo.ixe"]
  fun o => o.natCells && o.command == "verify-exe" && o.verifyExe == some "foo" &&
    o.closure == some "foo.ixe" && o.cert.isNone

#guard parseCheck
  ["verify-exe", "foo", "--nat-cells", "--closure", "foo.ixe", "--cert", "foo.cert",
    "--root", "main", "--stack", "65536", "--region", "1048576", "--isa", "v3"]
  fun o => o.natCells && o.cert == some "foo.cert" && o.roots == ["main"] &&
    o.layout.stack == 65536 && o.layout.region == 1048576 && o.isa == some .v3

-- Fail-closed refusals.
#guard isErr (Cli.parse ["compile", "foo.ixe", "--nat-cells", "-o", "foo.o"])
#guard isErr (Cli.parse ["compile", "foo.ixe", "--nat-cells", "--shape-only", "-o", "foo.o"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--machine", "--exe", "foo"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--stdin", "--exe", "foo"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--rc", "off", "-o", "foo.o"])
#guard isErr (Cli.parse
  ["compile", "foo.ixe", "--nat-cells", "--replay-only", "--cert-mode", "02", "--exe", "foo"])
#guard isErr (Cli.parse ["check-cert", "foo.ixe", "--nat-cells"])
#guard isErr (Cli.parse ["verify-exe", "foo", "--nat-cells"])
#guard isErr (Cli.parse
  ["verify-exe", "foo", "--nat-cells", "--closure", "foo.ixe", "--expect-target",
    "0000000000000000000000000000000000000000000000000000000000000000"])
-- Standard (non-`--nat-cells`) `verify-exe` still refuses `--cert`.
#guard isErr (Cli.parse ["verify-exe", "foo", "--cert", "foo.cert"])
#guard isOk (Cli.parse ["verify-exe", "foo", "--closure", "foo.ixe"])

/-! ## Pure `cellsRouteOf?` + trailer round-trip & tamper checks -/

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

/-- Exercises the exact route-dispatch + self-verification + tamper-rejection path wired into
`Cli.compileCellsCertifiedCore` and `Cli.verifyCellsExeCore`. -/
def checkCellsCliDispatch : String :=
  let cfg : Config := { names := ["idNat"] }
  match produceOptCells cfg pIdNat [] 1 with
  | .error e => s!"produceOpt:{e.code}:{e.message}"
  | .ok (cert, art) =>
    let certBytes := encodeCellsOpt cert
    if Recheck.Codec.cellsRouteOf? certBytes != some .cellsOpt then "route tag mismatch"
    else
      match buildCellsExe art {} with
      | .error e => s!"buildExe:{e.code}:{e.message}"
      | .ok ⟨_, ce⟩ =>
        match verifyCellsOptExeBytes cfg pIdNat [] 1 [] {} certBytes ce.checked.bytes with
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
                  match verifyCellsOptTrailedExeBytes cfg pIdNat [] 1 [] {} (flipLast shipped) with
                  | .ok _ => "tampered shipped accepted"
                  | .error _ => ""

#guard checkCellsCliDispatch == ""

end IxCCTests.Cli.CellsCliTests
