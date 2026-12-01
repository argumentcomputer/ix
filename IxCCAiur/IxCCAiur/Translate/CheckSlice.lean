import IxCCAiur.Translate.Front
import IxCCAiur.Translate.Slice.Data

/-! # ixvm-translate-check

Runs the decided check `Manifest.agrees` of the slice's manifest on the source program the
driver's front half returns (`ixvm-translate-check IXE EQUATIONS ROOT`). By
`Manifest.agrees_sound` a `true` gives `IxccSlice.Facts` of that program, the hypothesis of
every theorem of the slice. -/

open IxCC IxCC.AiurBackend

def main (args : List String) : IO UInt32 := do
  match args with
  | [ixe, eq, root] =>
    let t0 ← IO.monoMsNow
    let (p, _) ← Translate.frontOfFiles ixe eq root
    let t1 ← IO.monoMsNow
    let ok := IxccSlice.manifest.agrees p
    -- print the result before reading the clock, so that the check is inside the interval
    IO.println s!"agrees: {ok}"
    let t2 ← IO.monoMsNow
    IO.println s!"(front {t1 - t0} ms, check {t2 - t1} ms, {p.size} constants)"
    return if ok then 0 else 1
  | _ =>
    IO.eprintln "usage: ixvm-translate-check IXE EQUATIONS ROOT"
    return 2
