import Std.Data.HashMap

/-! # Translation log classifier (`Scripts/ClassifyTranslateLog.lean`)

Summarizes `ixcc_ok`, `ixcc_fail`, and `ixcc_sat` trace lines emitted when
checking `IxCCAiur/Translate/All.lean`. Pure Lean 4 replacement for
`IxCC/IxCCTranslate/Tools/box/classify.py`.

Usage:
  `lean --run Scripts/ClassifyTranslateLog.lean <all.out> [maxLen] [topN]`
  `lean --run Scripts/ClassifyTranslateLog.lean --self-test`
-/

namespace ClassifyTranslateLog

private def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def findMarker? (line : String) : Option (String × String) :=
  let kinds := ["ok", "fail", "sat", "arrow"]
  kinds.findSome? fun kind =>
    let pat := s!"ixcc_{kind}\t"
    match line.splitOn pat with
    | _ :: rest :: tail =>
      some (kind, pat.intercalate (rest :: tail))
    | _ => none

/-- Match `[dep] via <origin>: [<cls>]` at the start of `msg`. -/
private def matchDepVia? (msg : String) : Option (String × String) := do
  let rest ← (msg.dropPrefix? "[dep] via ").map (·.toString)
  let parts := rest.splitOn ": ["
  match parts with
  | origin :: after :: _ =>
    if origin.isEmpty || origin.toList.any Char.isWhitespace then none
    else
      let cs := after.toList
      let cls := cs.takeWhile isWordChar
      let rem := cs.dropWhile isWordChar
      if !cls.isEmpty && rem.head? == some ']' then
        some (origin, String.ofList cls)
      else
        none
  | _ => none

/-- Match leading `[<word>]` at the start of `msg`. -/
private def matchLeadingClass? (msg : String) : Option String :=
  match msg.toList with
  | '[' :: rest =>
    let cls := rest.takeWhile isWordChar
    let rem := rest.dropWhile isWordChar
    if !cls.isEmpty && rem.head? == some ']' then some (String.ofList cls) else none
  | _ => none

/-- Drop everything from `⟪` onward, collapse ASCII whitespace runs to a single space,
and take at most `maxLen` characters. -/
private def normalizeMsg (msg : String) (maxLen : Nat) : String := Id.run do
  let cut := (msg.splitOn "⟪").headD msg
  let mut out : Array Char := #[]
  let mut inWs := false
  for c in cut.toList do
    if c.isWhitespace then
      if !inWs then
        out := out.push ' '
        inWs := true
    else
      out := out.push c
      inWs := false
  let chars := out.toList.take maxLen
  return String.ofList chars

private def summarize (content : String) (maxLen topN : Nat) : String := Id.run do
  let mut okCount : Nat := 0
  let mut fail : Array (String × String) := #[]
  let mut satCount : Nat := 0
  let mut satMs : Array Nat := #[]
  let mut kernMs : Array Nat := #[]
  for line in content.splitOn "\n" do
    if let some (kind, payload) := findMarker? line then
      let rest := payload.splitOn "\t"
      if kind == "ok" then
        okCount := okCount + 1
      else if kind == "fail" then
        let name := rest.headD ""
        let msg := (rest.drop 2).headD ""
        fail := fail.push (name, msg)
      else if kind == "sat" then
        satCount := satCount + 1
        let mut elabMs := 0
        let mut kern := 0
        for field in rest.drop 1 do
          match field.splitOn "=" with
          | [k, v] =>
            if k == "elab_ms" then elabMs := v.toNat?.getD 0
            else if k == "kernel_ms" then kern := v.toNat?.getD 0
          | _ => pure ()
        satMs := satMs.push elabMs
        kernMs := kernMs.push kern
  let mut lines : Array String := #[]
  lines := lines.push s!"ok {okCount} fail {fail.size} sat theorems {satCount}"
  if !satMs.isEmpty then
    let s := satMs.qsort (· < ·)
    let sumS := s.foldl (· + ·) 0
    let med := s[s.size / 2]!
    let p90 := s[(s.size * 9) / 10]!
    let maxS := s[s.size - 1]!
    let sumK := kernMs.foldl (· + ·) 0
    let maxK := kernMs.foldl Nat.max 0
    lines := lines.push s!"elab_ms: sum {sumS} median {med} p90 {p90} max {maxS} | kernel_ms sum {sumK} max {maxK}"
  let mut direct : Std.HashMap String (Array (String × String)) := {}
  let mut dep : Std.HashMap String Nat := {}
  for (n, msg) in fail do
    if let some (origin, _) := matchDepVia? msg then
      dep := dep.insert origin (dep.getD origin 0 + 1)
    else if msg.startsWith "[dep]" then
      dep := dep.insert "(earlier)" (dep.getD "(earlier)" 0 + 1)
    else
      let cls := (matchLeadingClass? msg).getD "?"
      direct := direct.insert cls ((direct.getD cls #[]).push (n, msg))
  let directTotal := direct.fold (init := 0) fun acc _ v => acc + v.size
  let depTotal := dep.fold (init := 0) fun acc _ v => acc + v
  lines := lines.push s!"direct failures {directTotal} dependent {depTotal}"
  let sortedDirect := direct.toArray.qsort fun a b =>
    if a.2.size != b.2.size then a.2.size > b.2.size else a.1 < b.1
  for (cls, entries) in sortedDirect do
    lines := lines.push s!"[{cls}] {entries.size}"
    let mut sub : Std.HashMap String Nat := {}
    for (_, m) in entries do
      let k := normalizeMsg m maxLen
      sub := sub.insert k (sub.getD k 0 + 1)
    let sortedSub := sub.toArray.qsort fun a b =>
      if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
    for (k, cnt) in sortedSub.extract 0 topN do
      lines := lines.push s!"      {cnt} {k}"
    let exNames := (entries.extract 0 3).toList.map (fun p => s!"'{p.1}'")
    lines := lines.push s!"      e.g. [{", ".intercalate exNames}]"
  let sortedDep := dep.toArray.qsort fun a b =>
    if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let topDeps := (sortedDep.extract 0 15).toList.map fun (k, v) => s!"('{k}', {v})"
  lines := lines.push s!"top blockers (origin -> dependents): [{", ".intercalate topDeps}]"
  return "\n".intercalate lines.toList ++ "\n"

private def selfTest : IO Unit := do
  let sample := String.intercalate "\n" [
    "info: ixcc_ok\tFoo.a",
    "info: ixcc_ok\tFoo.b",
    "info: ixcc_sat\tFoo.a\telab_ms=10\tkernel_ms=3",
    "info: ixcc_sat\tFoo.b\telab_ms=30\tkernel_ms=7",
    "info: ixcc_fail\tFoo.c\t0\t[elab] bad   term ⟪secret⟫",
    "info: ixcc_fail\tFoo.d\t0\t[dep] via Foo.c: [elab]",
    "info: ixcc_fail\tFoo.e\t0\t[dep] earlier"
  ]
  let out := summarize sample 90 4
  for needle in [
    "ok 2 fail 3 sat theorems 2",
    "elab_ms: sum 40 median 30 p90 30 max 30 | kernel_ms sum 10 max 7",
    "direct failures 1 dependent 2",
    "[elab] 1",
    "      1 [elab] bad term ",
    "('Foo.c', 1)",
    "('(earlier)', 1)"
  ] do
    unless (out.splitOn needle).length > 1 do
      throw <| IO.userError s!"ClassifyTranslateLog self-test missing {repr needle} in:\n{out}"

end ClassifyTranslateLog

def main (args : List String) : IO UInt32 := do
  ClassifyTranslateLog.selfTest
  match args with
  | ["--self-test"] =>
    IO.println "[classify-translate-log] self-test passed."
    return 0
  | path :: rest =>
    let maxLen := (rest.head?.bind String.toNat?).getD 70
    let topN := ((rest.drop 1).head?.bind String.toNat?).getD 6
    let bytes ← IO.FS.readBinFile path
    let content := match String.fromUTF8? bytes with
      | some s => s
      | none =>
        String.ofList <| (List.range bytes.size).map fun i =>
          let b := bytes[i]!
          if b < 128 then Char.ofNat b.toNat else '?'
    IO.print (ClassifyTranslateLog.summarize content maxLen topN)
    return 0
  | [] =>
    IO.eprintln "usage: ClassifyTranslateLog.lean <all.out> [maxLen] [topN]"
    return 2
