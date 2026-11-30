import IxCC.Link.Produce
import IxCC.Link.Fir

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

def main (args : List String) : IO UInt32 := do
  match args with
  | ["digest", dir] => digest dir
  | _ =>
    IO.println "usage: nat-unit digest DIR"
    return 2

end IxCCTests.Link.NatUnit

def main (args : List String) : IO UInt32 := IxCCTests.Link.NatUnit.main args
