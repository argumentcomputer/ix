import IxCC.Link.Produce
import IxCC.Link.Fir
import IxCC.Link.Route
import IxCCTests.Link.Tiny

/-! # `nat-unit`: the `Nat` unit's image (`IxCCTests.Link.NatUnit`)

`nat-unit digest DIR` reads `DIR/natlib.ixe` and `DIR/natlib.equations.json` (the library's closure
frozen with the twenty entries as roots, lane N0's `bignat-unit-probe freeze`), produces the
unit's image (`IxCC.Link.produceImage`) twice and checks the two are byte-identical, prints its
size and BLAKE3 digest, links the unit into itself (`linkFir`, real keys on both sides) and runs a
few entries at `Fir` in the unit and in the linked program on literals at and above `2^63`. -/

namespace IxCCTests.Link.NatUnit

open IxCC IxCC.Link

def renderResult (r : Sem.Result Fir.Val) : String :=
  match r with
  | .ok (.lit (.nat n)) => s!"{n}"
  | .ok (.ctor c fs) => s!"ctor tag {c.tag}/{fs.length}"
  | .ok _ => "other value"
  | .timeout => "timeout"
  | .stuck => "stuck"
  | .trap => "trap"
  | .resource _ => "resource"

def cases : List (Lam.Prim × Nat × Nat) :=
  [ (.natAdd, 2 ^ 64, 1), (.natAdd, 2 ^ 63 - 1, 1), (.natSub, 2 ^ 65, 3), (.natMul, 2 ^ 40, 2 ^ 40)
  , (.natDiv, 2 ^ 100, 7), (.natMod, 2 ^ 100, 7), (.natBeq, 2 ^ 70, 2 ^ 70), (.natBlt, 2 ^ 70, 5)
  , (.natShl, 3, 100), (.natShr, 2 ^ 130, 64), (.natGcd, 2 ^ 80, 2 ^ 70 * 3) ]

def digest (dir : System.FilePath) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile (dir / "natlib.ixe")
  let eqs ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "natlib.equations.json")))
  let t0 ← IO.monoMsNow
  let img ← IO.ofExcept (produceImage bytes eqs)
  let t1 ← IO.monoMsNow
  let b := img.bytes
  IO.println s!"image: {img.prog.size} functions, {img.prog.ctors.length} constructors, \
    {img.entries.length} entries, {b.size} canonical bytes; produced in {t1 - t0} ms"
  IO.println s!"digest (BLAKE3 of the canonical bytes): {img.digest.toHex}"
  let img2 ← IO.ofExcept (produceImage bytes eqs)
  let same := img2.bytes.data == b.data
  IO.println s!"reproducible (second production byte-identical): {same}"
  match linkFir img.prog img.prog with
  | .error e =>
    IO.println s!"link: refused: {e}"
    return 1
  | .ok r =>
    IO.println s!"link (unit into itself): ok, {r.prog.size} functions, {r.prog.ctors.length} \
      constructors, offset {r.offset}, pinned pairs {r.pairs}"
    let mut ok := same
    for (op, x, y) in cases do
      match img.entry op with
      | some g =>
        let u := Fir.run img.prog 1000000 g (natArgsOf [x, y])
        let q := Fir.run r.prog 1000000 (img.prog.size + g) (natArgsOf [x, y])
        let expect := match op.sem [x, y] with
          | some (.nat n) => s!"{n}"
          | some (.bool b) => s!"ctor tag {if b then 1 else 0}/0"
          | none => "none"
        let su := renderResult u
        let sq := renderResult q
        IO.println s!"  {op.name} {x} {y}: unit {su}, linked {sq}, Lean {expect}"
        ok := ok && su == sq && su == expect
      | none =>
        IO.println s!"  {op.name}: no entry"
        ok := false
    IO.println s!"nat-unit: {if ok then "ok" else "FAILED"}"
    return if ok then 0 else 1

def loadImage (dir : System.FilePath) : IO UnitImage := do
  let bytes ← IO.FS.readBinFile (dir / "natlib.ixe")
  let eqs ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "natlib.equations.json")))
  IO.ofExcept (produceImage bytes eqs)

/-- `nat-unit witness UNITDIR CLOSURE EQUATIONS ROOT`: the program's plain-RC certificate with the unit
linked (`produceLinked`), then the linked route on it (`runLinked`): accepted, or declined with
every O13/O14 site (`natOverflowSites`), the unit's and the program's apart. `UNITDIR = tiny` links
`IxCCTests.Link.Tiny.tinyUnit` (both hypotheses proved of it) instead of the library. -/
def witness (unitDir closure equations : System.FilePath) (root : String) : IO UInt32 := do
  let img ← if unitDir.toString == "tiny" then pure IxCCTests.Link.Tiny.tinyUnit else loadImage unitDir
  let uid : UnitId :=
    { env := img.digest, entries := [], compiler := compilerAddress Lean.versionString "RcReplay.produceFir"
      image := img.digest }
  let bytes ← IO.FS.readBinFile closure
  let eqs ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile equations))
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  let (hints, _) ← IO.ofExcept (Src.AutoHints.normalizeEquationsJson env eqs [root])
  let inp ← match Recheck.ingress bytes hints [] with
    | .ok i => pure i
    | .error e => throw (IO.userError e.render)
  let cfg : Recheck.Config := {}
  let t0 ← IO.monoMsNow
  match produceLinked cfg inp img with
  | .error e =>
    IO.println s!"produceLinked: refused: {e.render}"
    return 1
  | .ok p =>
    let t1 ← IO.monoMsNow
    let base := p.front.fir.size - img.prog.size
    IO.println s!"produced in {t1 - t0} ms: linked Fir {p.front.fir.size} functions (program {base}, \
      unit {img.prog.size}), certificate {p.text.length} characters"
    if let some cand₀ := Cfg.Rc.generate p.front.fir p.own.bodies then
      let sites := natOverflowSites (Cfg.Rc.Raw.withLayout p.front.fir cand₀)
      let inUnit (s : OverflowSite) : Bool := match s with
        | .literal f _ _ => decide (base ≤ f)
        | .word f _ _ => decide (base ≤ f)
      IO.println s!"O13/O14 sites: {sites.length} ({(sites.filter inUnit).length} in the unit)"
      for s in sites.take 40 do
        IO.println s!"  {if inUnit s then "unit" else "program"} {s.render}"
    match runLinked uid img (cfg.forInput inp) inp.program p.cert with
    | .ok a =>
      let t2 ← IO.monoMsNow
      IO.println s!"runLinked: ACCEPTED in {t2 - t1} ms: object {a.backend.object.size} bytes, Lir \
        {a.front.lowered.program.funcs.size} functions, {a.roots.length} roots"
      return 0
    | .error e =>
      IO.println s!"runLinked: declined: {e.render}"
      return 3

/-- `nat-unit write DIR OUT`: produce the image from `DIR`'s closure, write its canonical bytes to `OUT`
(the input of `tests-nat-unit`), its digest to `OUT.blake3` and the BLAKE3 of each library source
(`librarySources`, read from the current directory, the IxCC package) to `OUT.sources`, check that they decode back to the same bytes, print the digest. -/
def write (dir out : System.FilePath) : IO UInt32 := do
  let img ← loadImage dir
  let b := img.bytes
  IO.FS.writeBinFile out b
  IO.FS.writeFile (out.toString ++ ".blake3") (img.digest.toHex ++ "\n")
  -- the library sources the closure was frozen from (run from the IxCC package directory)
  let mut manifest := ""
  for p in librarySources do
    manifest := manifest ++ s!"{(Ixon.Address.blake3 (← IO.FS.readBinFile p)).toHex}  {p}\n"
  IO.FS.writeFile (out.toString ++ ".sources") manifest
  match UnitImage.decode b with
  | .ok img2 =>
    let same := img2.bytes.data == b.data
    IO.println s!"wrote {out}: {b.size} bytes, BLAKE3 {img.digest.toHex}; decodes back identically: {same}"
    return if same then 0 else 1
  | .error e =>
    IO.println s!"wrote {out}, but it does not decode: {e}"
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["digest", dir] => digest dir
  | ["write", dir, out] => write dir out
  | ["witness", unitDir, closure, equations, root] => witness unitDir closure equations root
  | _ =>
    IO.println "usage: nat-unit digest DIR | nat-unit write DIR OUT | nat-unit witness UNITDIR CLOSURE EQUATIONS ROOT"
    return 2

end IxCCTests.Link.NatUnit

def main (args : List String) : IO UInt32 := IxCCTests.Link.NatUnit.main args
