import IxCCAiur.Driver
import IxCCAiur.Mutable.Elab.WitnessIO
import IxCC.Recheck.Rc.Produce
import Aiur.Mutable.Export
import Ix.Frontend.Elab.CircuitEntryV2

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Certified `VerifyElabV2` → `IxCCAiur.Mutable` Goldilocks v3 `.ixa` Compiler CLI (`IxCCAiur.Mutable.Elab.Compile`)

Compiles a Lean-exported `.ixe` closure (from `ix-compile`) through:
1. `Driver.frontAutoCertified` (`Recheck.ingress` → `Recheck.produce` → `Recheck.runFir`),
2. `IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness` (`starkFirOpt` + Perceus/FBIP
   `checkOwnedAuto` + `witnessShapeCert` + `lowerOwnPlainWithCert` + witness-stream ingress
   `rt_witness_fill` / `rt_read_witness_bytes` / `witness_main<i>`),
3. Certified Goldilocks `typecheckWithoutTables` (both base `prog` and extended `progW`),
4. `Aiur.Mutable.compileBytecodeChecked` + `Aiur.Mutable.encodeProgramBytes` → Goldilocks v3 `.ixa`
   package directly decodable by Rust `aiur::artifact::Package::decode` and provable by
   `aiur::trace::stark::MutableStarkBackend`!

Usage:
  elab-mut-compile <input.ixe> <root_name> [--out <out.ixa>] [--plain]
-/

namespace IxCCAiur.Mutable.Elab.Compile

open IxCC
open IxCC.AiurBackend
open IxCCAiur.Mutable
open IxCCAiur.Mutable.Elab.WitnessIO
open Aiur.Mutable

/-- Count raw string literals (`Fir.Arg.lit (.str _)`) remaining in a `Fir.Code` term. -/
private def countStrArg : IxCC.Fir.Arg → Nat
  | .lit (.str _) => 1
  | _ => 0

private def countStrRhs : IxCC.Fir.Rhs → Nat
  | .arg a => countStrArg a
  | .ctor _ as | .prim _ as | .call _ as => as.foldl (fun acc a => acc + countStrArg a) 0
  | .proj .. => 0

mutual
private def countStrCode : IxCC.Fir.Code → Nat
  | .bind _ r k => countStrRhs r + countStrCode k
  | .jp _ _ _ b k => countStrCode b + countStrCode k
  | .jmp _ as | .tcall _ as => as.foldl (fun acc a => acc + countStrArg a) 0
  | .case _ alts d => countStrAlts alts + countStrOpt d
  | .ret a => countStrArg a
  | .trap => 0

private def countStrAlts : List IxCC.Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countStrCode b + countStrAlts rest

private def countStrOpt : Option IxCC.Fir.Code → Nat
  | none => 0
  | some c => countStrCode c
end

/-- Diagnostic summary of any `Lit.str` occurrences in an `IxCC.Fir.Program`. -/
def strLitDiagnostics (fir : IxCC.Fir.Program) : Nat × List (IxCC.Fir.FunId × Nat) :=
  fir.funList.foldl (fun (tot, bad) (fid, fd) =>
    let n := countStrCode fd.body
    if n > 0 then (tot + n, bad ++ [(fid, n)]) else (tot, bad)) (0, [])

private def bigNatArg (a : IxCC.Fir.Arg) : List Nat :=
  match a with
  | .lit (.nat n) => if n ≥ IxCCAiur.Mutable.PrimSpec.natLimit then [n] else []
  | _ => []

private def bigNatRhs : IxCC.Fir.Rhs → List (String × List Nat)
  | .arg a => let xs := bigNatArg a; if xs.isEmpty then [] else [("arg", xs)]
  | .ctor _ as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [("ctor", xs)]
  | .prim op as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [(reprStr op, xs)]
  | .call f as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [(s!"call f{f}", xs)]
  | .proj .. => []

mutual
private def bigNatCode : IxCC.Fir.Code → List (String × List Nat)
  | .bind _ r k => bigNatRhs r ++ bigNatCode k
  | .jp _ _ _ b k => bigNatCode b ++ bigNatCode k
  | .jmp _ as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [("jmp", xs)]
  | .tcall f as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [(s!"tcall f{f}", xs)]
  | .case _ alts d => bigNatAlts alts ++ bigNatOpt d
  | .ret a => let xs := bigNatArg a; if xs.isEmpty then [] else [("ret", xs)]
  | .trap => []

private def bigNatAlts : List IxCC.Fir.Alt → List (String × List Nat)
  | [] => []
  | .mk _ b :: rest => bigNatCode b ++ bigNatAlts rest

private def bigNatOpt : Option IxCC.Fir.Code → List (String × List Nat)
  | none => []
  | some c => bigNatCode c
end

def bigNatDiagnostics (fir : IxCC.Fir.Program) : List (IxCC.Fir.FunId × List (String × List Nat)) :=
  fir.funList.filterMap fun (fid, fd) =>
    let bs := bigNatCode fd.body
    if bs.isEmpty then none else some (fid, bs)

structure CliOpts where
  ixePath     : String := ""
  roots       : List String := []
  outPath     : Option String := none
  dumpFixtures : Option String := none
  plain       : Bool := false
  deriving Repr

def parseArgs : List String → CliOpts → Except String CliOpts
  | [], o =>
    if o.dumpFixtures.isSome && o.ixePath.isEmpty then .ok o
    else if o.ixePath.isEmpty || o.roots.isEmpty then
      .error "usage: elab-mut-compile <input.ixe> <root1> [...] [--out <out.ixa>] [--plain] [--dump-fixtures <dir>]"
    else .ok o
  | "--out" :: p :: rest, o => parseArgs rest { o with outPath := some p }
  | "--dump-fixtures" :: d :: rest, o => parseArgs rest { o with dumpFixtures := some d }
  | "--plain" :: rest, o => parseArgs rest { o with plain := true }
  | arg :: rest, o =>
    if o.ixePath.isEmpty then parseArgs rest { o with ixePath := arg }
    else parseArgs rest { o with roots := o.roots ++ [arg] }

def dumpAndVerifyFixtures (dir : String) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut manifestLines : List String := []
  let mut failed : Nat := 0
  for (name, expected, pubWords, witArr) in Ix.Frontend.Elab.CircuitEntryV2.allCircuitFixtures do
    let actual := Ix.Frontend.Elab.CircuitEntryV2.evalEntryWithWords pubWords witArr
    let ok := actual == expected
    if !ok then
      IO.eprintln s!"[fixtures] FAIL {name}: expected={expected}, actual={actual}"
      failed := failed + 1
    else
      IO.println s!"[fixtures] PASS {name}: out={actual}, pubWords={pubWords.size}, witBytes={witArr.size}"
    -- Write 64-byte public digest (16 x u32_le) and raw witness bytes
    let mut pubBa := ByteArray.empty
    for w in pubWords do
      pubBa := Ix.Frontend.Elab.CircuitEntryV2.pushU32LEBytes pubBa w
    let witBa := Ix.Frontend.Elab.CircuitEntryV2.sliceToByteArray witArr 0 witArr.size
    IO.FS.writeBinFile s!"{dir}/{name}.pub" pubBa
    IO.FS.writeBinFile s!"{dir}/{name}.wit" witBa
    manifestLines := manifestLines ++ [s!"{name} {expected} {witBa.size}"]
  IO.FS.writeFile s!"{dir}/manifest.txt" ("\n".intercalate manifestLines ++ "\n")
  if failed > 0 then
    IO.eprintln s!"[fixtures] {failed} fixture(s) FAILED"
    return 1
  IO.println s!"[fixtures] ALL {manifestLines.length} fixtures verified and written to {dir}"
  return 0

private def gkeyCid? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ => some c
  | .byName c _ => some c
  | _ => none

def diagnoseLamBudget (bytes : ByteArray) (roots : List String)
    (ci : Driver.CertifiedFrontInputs) : IO Unit := do
  match Recheck.ingressAuto bytes roots ci.limits with
  | .error e => IO.eprintln s!"[diag] ingressAuto error: {e.message}"
  | .ok inp =>
    let cfg := Recheck.Config.forInput {} inp
    match Recheck.produceSource cfg inp with
    | .error e => IO.eprintln s!"[diag] produceSource error: {e.message}"
    | .ok ps =>
      match IxCC.Lam.erase ps.src ps.checked with
      | .error e => IO.eprintln s!"[diag] Lam.erase error: {e.message}"
      | .ok (lam, _) =>
        let cap := IxCC.Anf.maxLamNodes
        let namedMap := match IxCC.Src.AutoHints.extractNamedMap inp.env with
          | .ok m => m
          | .error _ => {}
        let addrToName : Std.HashMap IxCC.Ixon.Address String :=
          namedMap.toList.foldl (init := {}) fun m (nm, a) => m.insert a nm
        let sizes := lam.globalList.filterMap fun (gid, gl) =>
          let n := IxCC.Anf.lamNodesUpTo (cap * 4) gl.body
          if n > cap / 2 then
            let nm := match gkeyCid? gl.key with
              | some cid =>
                match ps.src.consts.get? cid with
                | some ce => addrToName.getD ce.addr s!"cid={cid}"
                | none => s!"cid={cid}"
              | none => s!"gid={gid}"
            some (n, gid, nm)
          else none
        let sorted := sizes.toArray.qsort (fun a b => a.1 > b.1)
        IO.eprintln s!"[diag] Lam globals > {cap/2} nodes (cap={cap}, total={lam.globalList.length}):"
        for (n, gid, nm) in sorted.toList.take 15 do
          IO.eprintln s!"  nodes={n} gid={gid} name={nm}"

def run (o : CliOpts) : IO UInt32 := do
  if let some dir := o.dumpFixtures then
    let rc ← dumpAndVerifyFixtures dir
    if rc != 0 || o.ixePath.isEmpty then return rc
  let t0 ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile o.ixePath
  let tRead ← IO.monoMsNow
  IO.println s!"[elab-mut-compile] read {o.ixePath} ({bytes.size} B) in {tRead - t0} ms"
  let ci := Driver.certifiedFrontInputs none { dictSpecFirst := true }
  let inp ← match Recheck.ingressAuto bytes o.roots ci.limits with
    | .error e =>
      IO.eprintln s!"[elab-mut-compile] ingressAuto ERROR: {e.message}"
      return 1
    | .ok i => pure i
  let rcCfg := Recheck.Config.forInput {} inp
  let front ← match Recheck.RcReplay.produceFir rcCfg inp (nativeArrays := true) with
    | .error e =>
      IO.eprintln s!"[elab-mut-compile] RcReplay.produceFir ERROR: {e.message}"
      diagnoseLamBudget bytes o.roots ci
      return 1
    | .ok f => pure f
  let fir := front.rawFir
  let tFront ← IO.monoMsNow
  let (strTot, strBad) := strLitDiagnostics fir
  let bigNats := bigNatDiagnostics fir
  let bigNatsOpt := bigNatDiagnostics (starkFirOpt fir)
  IO.println s!"[elab-mut-compile] RcReplay.produceFir(nativeArrays=true) OK in {tFront - tRead} ms: firFns={fir.funList.length}, ctors={fir.ctors.length}, exports={fir.exports}, arrayPrims={front.tableStats.arrayAccepted.size}, strLits={strTot}, bigNatsRaw={bigNats.length}, bigNatsOpt={bigNatsOpt.length}"
  if !bigNatsOpt.isEmpty then
    IO.eprintln s!"[elab-mut-compile] bigNatsOpt (first 10): {repr (bigNatsOpt.take 10)}"
  if strTot > 0 then
    IO.eprintln s!"[elab-mut-compile] WARNING: {strTot} Lit.str found in {strBad.length} FIR functions (first 10: {repr (strBad.take 10)})"
  if o.plain then
    match compileFirToMutable fir with
    | .error e =>
      IO.eprintln s!"[elab-mut-compile] compileFirToMutable ERROR: {e}"
      return 1
    | .ok (_, prog) =>
      let tLow ← IO.monoMsNow
      let fp := prog.toField PrimSpec.GF
      match typecheckWithoutTables fp with
      | .error e =>
        IO.eprintln s!"[elab-mut-compile] typecheckWithoutTables ERROR: {repr e}"
        return 1
      | .ok () =>
        let tTc ← IO.monoMsNow
        let entries := (List.range fir.exports.length).map entryName
        IO.println s!"[elab-mut-compile] plain compileFirToMutable OK in {tLow - tFront} ms (tc={tTc - tLow} ms): mutFns={prog.functions.length}, noMemo={prog.noMemoize}, entries={entries}"
        if let some outP := o.outPath then
          match Examples.compileToBytecodeFast fir entries with
          | .error e =>
            IO.eprintln s!"[elab-mut-compile] compileToBytecodeFast ERROR: {e}"
            return 1
          | .ok bc =>
            match encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val none with
            | .error e =>
              IO.eprintln s!"[elab-mut-compile] encodeProgramBytes ERROR: {e}"
              return 1
            | .ok pkgBytes =>
              IO.FS.writeBinFile outP pkgBytes
              let tEnd ← IO.monoMsNow
              IO.println s!"[elab-mut-compile] wrote {outP} ({pkgBytes.size} B, v{mutBytecodeVersion bc}, bcFns={bc.functions.length}) in {tEnd - tTc} ms (total {tEnd - t0} ms)"
        return 0
  else
    match hcomp : compileFirToMutableWithWitness fir with
    | .error e =>
      IO.eprintln s!"[elab-mut-compile] compileFirToMutableWithWitness ERROR: {e}"
      return 1
    | .ok (_, prog, progW) =>
      let tLow ← IO.monoMsNow
      let fpBase := prog.toField PrimSpec.GF
      match typecheckWithoutTables fpBase with
      | .error e =>
        IO.eprintln s!"[elab-mut-compile] base prog typecheckWithoutTables ERROR: {repr e}"
        return 1
      | .ok () =>
        let fpW := progW.toField PrimSpec.GF
        match htcW : typecheckWithoutTables fpW with
        | .error e =>
          IO.eprintln s!"[elab-mut-compile] progW typecheckWithoutTables ERROR: {repr e}"
          return 1
        | .ok () =>
          let tTc ← IO.monoMsNow
          let entries := (List.range fir.exports.length).map witnessEntryName
          IO.println s!"[elab-mut-compile] compileFirToMutableWithWitness OK in {tLow - tFront} ms (tc={tTc - tLow} ms): baseFns={prog.functions.length}, witFns={progW.functions.length}, noMemo={progW.noMemoize}, entries={entries}"
          if let some outP := o.outPath then
            match compileBytecodeChecked fpW
                (compileFirToMutableWithWitness_typecheck_of_withoutTables hcomp htcW)
                entries with
            | .error e =>
              IO.eprintln s!"[elab-mut-compile] compileBytecodeChecked ERROR: {e}"
              return 1
            | .ok bc =>
              match encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val none with
              | .error e =>
                IO.eprintln s!"[elab-mut-compile] encodeProgramBytes ERROR: {e}"
                return 1
              | .ok pkgBytes =>
                IO.FS.writeBinFile outP pkgBytes
                let tEnd ← IO.monoMsNow
                IO.println s!"[elab-mut-compile] wrote {outP} ({pkgBytes.size} B, v{mutBytecodeVersion bc}, bcFns={bc.functions.length}) in {tEnd - tTc} ms (total {tEnd - t0} ms)"
          return 0

end IxCCAiur.Mutable.Elab.Compile

def main (argv : List String) : IO UInt32 := do
  match IxCCAiur.Mutable.Elab.Compile.parseArgs argv {} with
  | .error e =>
    IO.eprintln e
    return 2
  | .ok o => IxCCAiur.Mutable.Elab.Compile.run o
