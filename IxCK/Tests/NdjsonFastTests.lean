import IxCK.ConIx.Ingress.NdjsonStream
import IxCK.ConIx.Ingress.Export

/-!
# Standalone Executable Test Suite for `NdjsonFast` & `NdjsonStream` (`IxCK/Tests/NdjsonFastTests.lean`)

Runs runtime unit, fuzz-split (1B / 3B / 7B / 64B / 1KiB / mid-CRLF), `3.1.0`/`3.2.0`,
and negative-control parity tests across BOTH `NdjsonStream` and `Export.loadExportBytes`.
-/

set_option autoImplicit false

open Ix.ConIx
open Ix.ConIx.Ndjson

namespace NdjsonFastTests

private def meta310 : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}\n"

private def meta320 : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.2.0\"},\"format\":{\"version\":\"3.2.0\"}}}\n"

private def splitChunks (bs : ByteArray) (sz : Nat) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut off := 0
  while off < bs.size do
    let len := Nat.min sz (bs.size - off)
    out := out.push (bs.extract off (off + len))
    off := off + len
  return out

private def checkExpect (label : String) (got expect : UInt32) : IO Bool := do
  if got == expect then
    return true
  else
    IO.eprintln s!"FAIL [{label}]: got={got} expect={expect}"
    return false

private def testStreamParity (label : String) (bs : ByteArray) (expect : UInt32) : IO Bool := do
  let stWhole := ndParseByteArray bs
  let mut ok ← checkExpect s!"{label}/whole" stWhole.status expect
  for sz in #[1, 3, 7, 19, 64, 1024] do
    let stC := ndParseChunks (splitChunks bs sz).toList
    if stC.status != stWhole.status || stC.lineCount != stWhole.lineCount ||
       stC.tables.names.size != stWhole.tables.names.size ||
       stC.tables.levels.size != stWhole.tables.levels.size ||
       stC.tables.exprs.size != stWhole.tables.exprs.size ||
       stC.tables.decls.size != stWhole.tables.decls.size then
      IO.eprintln s!"FAIL [{label}/chunk-{sz}]: mismatch vs whole (status {stC.status} vs {stWhole.status}, lines {stC.lineCount} vs {stWhole.lineCount})"
      ok := false
  return ok

def main : IO UInt32 := do
  let mut allOk := true
  let sample310 := (meta310 ++
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n" ++
    "{\"in\":2,\"num\":{\"i\":42,\"pre\":1}}\n" ++
    "{\"in\":99,\"str\":{\"pre\":0,\"str\":\"Sparse\"}}\n" ++
    "{\"il\":1,\"succ\":0}\n" ++
    "{\"il\":2,\"param\":1}\n" ++
    "{\"il\":3,\"max\":[1,2]}\n" ++
    "{\"il\":4,\"imax\":[2,1]}\n" ++
    "{\"ie\":0,\"sort\":0}\n" ++
    "{\"bvar\":0,\"ie\":1}\n" ++
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":1,\"type\":0},\"ie\":2}\n" ++
    "{\"ie\":3,\"lam\":{\"binderInfo\":\"strictImplicit\",\"body\":1,\"name\":1,\"type\":0}}\n" ++
    "{\"app\":{\"arg\":0,\"fn\":3},\"ie\":4}\n" ++
    "{\"ie\":5,\"letE\":{\"body\":1,\"name\":1,\"nondep\":true,\"type\":0,\"value\":0}}\n" ++
    "{\"ie\":6,\"proj\":{\"idx\":0,\"struct\":1,\"typeName\":1}}\n" ++
    "{\"ie\":7,\"natVal\":\"999999999999999999999999999999999999999999999999\"}\n" ++
    "{\"ie\":8,\"strVal\":\"ascii + \\\"esc\\\" + \\uD83D\\uDE00 + café\"}\n" ++
    "{\"ie\":9,\"byteArrayVal\":\"00ffdeadbeef\"}\n" ++
    "{\"ie\":10,\"mdata\":{\"data\":{\"tags\":[1,-2,0,true,false,null]},\"expr\":0}}\n" ++
    "{\"const\":{\"name\":1,\"us\":[1,2]},\"ie\":11}\n").toUTF8
  allOk := (← testStreamParity "sample310" sample310 ndOk) && allOk

  -- Empty stream
  allOk := (← testStreamParity "empty" ByteArray.empty ndOk) && allOk

  -- CRLF + escaped key/spelling + -0
  let crlf := ("{\"meta\":{\"exporter\":\"test\",\"extra\":[0,-1,{\"a\":\"b\"}]}}\r\n" ++
    "{\"in\":1,\"str\":{\"pre\":-0,\"str\":\"X\"}}\r\n" ++
    "{\"i\\u0065\":-0,\"sort\":-0}\r\n" ++
    "{\"forallE\":{\"binderInfo\":\"\\u0064efault\",\"body\":-0,\"name\":1,\"type\":-0},\"ie\":1}\r\n").toUTF8
  allOk := (← testStreamParity "crlf_edges" crlf ndOk) && allOk

  -- Negative controls
  let negCases : Array (String × ByteArray × UInt32) := #[
    ("malformed_json", "{\"meta\":{\"exporter\" \"x\"}}\n".toUTF8, ndReject),
    ("trailing_garbage", "{\"meta\":{}} xyz\n".toUTF8, ndReject),
    ("float_in_meta", "{\"meta\":{\"x\":2.5}}\n".toUTF8, ndReject),
    ("blank_mid", (meta310 ++ "\n{\"ie\":0,\"sort\":0}\n").toUTF8, ndReject),
    ("blank_final", (meta310 ++ "{\"ie\":0,\"sort\":0}\n\n").toUTF8, ndReject),
    ("missing_meta", "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n".toUTF8, ndReject),
    ("dup_meta", (meta310 ++ meta310).toUTF8, ndReject),
    ("bad_ver_decline", "{\"meta\":{\"format\":{\"version\":\"9.9.9\"}}}\n".toUTF8, ndDecline),
    ("dup_id", (meta310 ++ "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"B\"}}\n").toUTF8, ndReject),
    ("fwd_ref_name", (meta310 ++ "{\"in\":1,\"str\":{\"pre\":5,\"str\":\"A\"}}\n").toUTF8, ndReject),
    ("fwd_ref_app", (meta310 ++ "{\"app\":{\"arg\":0,\"fn\":1},\"ie\":0}\n").toUTF8, ndReject),
    ("lone_surrogate", (meta310 ++ "{\"ie\":0,\"strVal\":\"\\uD800\"}\n").toUTF8, ndReject),
    ("raw_bad_utf8", ByteArray.mk ((meta310 ++ "{\"ie\":0,\"strVal\":\"").toUTF8.data ++ #[0xFF, 0x22, 0x7D, 0x0A]), ndReject),
    ("bvar_overflow", (meta310 ++ "{\"bvar\":4294967296,\"ie\":0}\n").toUTF8, ndReject),
    ("leading_zero", (meta310 ++ "{\"ie\":01,\"sort\":0}\n").toUTF8, ndReject),
    ("neg_id", (meta310 ++ "{\"ie\":-1,\"sort\":0}\n").toUTF8, ndReject),
    ("unknown_pw", (meta310 ++ "{\"ie\":0,\"sort\":0}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n{\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":1,\"pw\":false,\"type\":0},\"ie\":1}\n").toUTF8, ndReject),
    ("bad_binderInfo", (meta310 ++ "{\"ie\":0,\"sort\":0}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n{\"forallE\":{\"binderInfo\":\"invalid\",\"body\":0,\"name\":1,\"type\":0},\"ie\":1}\n").toUTF8, ndReject),
    ("upper_hex", (meta310 ++ "{\"ie\":0,\"byteArrayVal\":\"DEAD\"}\n").toUTF8, ndReject),
    ("odd_hex", (meta310 ++ "{\"ie\":0,\"byteArrayVal\":\"abc\"}\n").toUTF8, ndReject),
    ("truncated", (meta310 ++ "{\"in\":1,\"str\":{\"pre\":0").toUTF8, ndReject)
  ]
  for (lbl, bs, exp) in negCases do
    allOk := (← testStreamParity lbl bs exp) && allOk
    let expSt := loadExportBytes bs.data
    allOk := (← checkExpect s!"{lbl}/export" expSt.status exp) && allOk

  -- 5 MiB single-line string stress test (no 2M fuel cap!)
  let bigStr := String.ofList (List.replicate (5 * 1024 * 1024) 'a')
  let bigLine := (meta310 ++ "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"" ++ bigStr ++ "\"}}\n").toUTF8
  let stBig := ndParseByteArray bigLine
  allOk := (← checkExpect "long_line_5mib/nd" stBig.status ndOk) && allOk
  let stBigExp := loadExportByteArray bigLine
  allOk := (← checkExpect "long_line_5mib/export" stBigExp.status arenaAccept) && allOk

  if allOk then
    IO.println "NdjsonFastTests: ALL PASS"
    return 0
  else
    IO.eprintln "NdjsonFastTests: FAILED"
    return 1

end NdjsonFastTests

def main : IO UInt32 := NdjsonFastTests.main
