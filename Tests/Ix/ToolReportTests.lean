/-
  Cross-variant byte-4 discriminator tests for `Ix.Diagnostics.ToolReportKind`
  (`0xE9 0x0F 0x00 0x06`), `Ix.Cli.ClaimCmd` (`0xE6 0x00 0x06 0x52`), and
  `Ix.Diagnostics.BenchReportKind` (`0xE9 0x10 0x00 0x06`).
-/

module

public import Ix.Diagnostics.Report
public import Ix.Cli.ClaimCmd
public import Ix.Cli.CatalogCmd
public import Ix.Cli.MarginCmd

set_option autoImplicit false

public section

namespace Tests.Ix.ToolReportTests

open _root_.Ix.Diagnostics
open _root_.Ix.Cli

private def ensure (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw (IO.userError s!"ToolReportTests FAIL: {msg}")

private def checkVerifyReport : IO Unit := do
  let r := VerifyReport.mkCapped .accepted 0 "ix verify" "p.bin" none "ok" #[]
  let enc := r.encode
  ensure (peekToolReportKind? enc == some .verifyReport) "verify kind header"
  ensure ((VerifyReport.decode enc).isOk) "verify decode ok"
  for k in ([0x01, 0x02, 0x03, 0x04, 0x4D, 0x52, 0xFF] : List UInt8) do
    ensure (!(VerifyReport.decode (enc.set! 4 k)).isOk) s!"verify accepted byte4={k}"
  ensure (!(VerifyReport.decode (enc.push 0x00)).isOk) "verify accepted trailing byte"

private def checkCatalogReport : IO Unit := do
  let mut buf : ByteArray := ⟨#[0xE9, 0x0F, 0x00, 0x06, 0x02, 0x03]⟩
  buf := buf ++ ByteArray.mk (Array.replicate 64 0x11)
  buf := buf ++ ByteArray.mk #[2, 10, 1, 0, 0]
  ensure (peekToolReportKind? buf == some .catalogReport) "catalog kind header"
  ensure ((CatalogCmd.decodeCatalogVerifyResp buf).isOk) "catalog verify decode ok"
  for k in ([0x00, 0x01, 0x03, 0x04, 0x4D, 0x52, 0xFF] : List UInt8) do
    ensure (!(CatalogCmd.decodeCatalogVerifyResp (buf.set! 4 k)).isOk) s!"catalog accepted byte4={k}"
  ensure (!(CatalogCmd.decodeCatalogVerifyResp (buf.push 0x00)).isOk) "catalog accepted trailing byte"
  let mut mbuf : ByteArray := ⟨#[0xE9, 0x0F, 0x00, 0x06, 0x02, 0x05]⟩
  mbuf := mbuf ++ ByteArray.mk (Array.replicate 32 0x22)
  mbuf := mbuf ++ ByteArray.mk #[1, 2, 3, 1, 0x61]
  ensure ((CatalogCmd.decodeMergeAnonResp mbuf).isOk) "merge anon decode ok"
  for k in ([0x00, 0x01, 0x03, 0x04, 0x4D, 0x52, 0xFF] : List UInt8) do
    ensure (!(CatalogCmd.decodeMergeAnonResp (mbuf.set! 4 k)).isOk) s!"merge accepted byte4={k}"

private def checkMarginReport : IO Unit := do
  let entry : Ix.Margin.MarginEntry := { address := Address.blake3Pure "m0".toUTF8, name := some "m0" }
  let tbl ← IO.ofExcept (Ix.Margin.MarginTable.build #[entry])
  let enc := MarginCmd.encodeMarginTableIxon tbl
  ensure (peekToolReportKind? enc == some .marginReport) "margin kind header"
  ensure ((MarginCmd.decodeMarginTableIxon enc).isOk) "margin decode ok"
  for k in ([0x00, 0x01, 0x02, 0x04, 0x4D, 0x52, 0xFF] : List UInt8) do
    ensure (!(MarginCmd.decodeMarginTableIxon (enc.set! 4 k)).isOk) s!"margin accepted byte4={k}"
  ensure (!(MarginCmd.decodeMarginTableIxon (enc.push 0x00)).isOk) "margin accepted trailing byte"

private def checkRevealPreimage : IO Unit := do
  let info : Ix.RevealConstantInfo := .axio (some false) (some 0) none
  let enc := ClaimCmd.encodeRevealConstantInfoIxon info
  ensure (enc.extract 0 4 == ByteArray.mk #[0xE6, 0x00, 0x06, 0x52]) "reveal E6 header"
  ensure ((ClaimCmd.decodeRevealConstantInfoIxon enc).isOk) "reveal decode ok"
  let payload := enc.extract 4 enc.size
  -- Legacy E9 0F 0x52 and other E9 0F kinds rejected.
  for k in ([0x00, 0x01, 0x02, 0x03, 0x04, 0x4D, 0x52] : List UInt8) do
    let bad := ByteArray.mk #[0xE9, 0x0F, 0x00, 0x06, k] ++ payload
    ensure (!(ClaimCmd.decodeRevealConstantInfoIxon bad).isOk) s!"reveal accepted E9 0F {k}"
  -- Full ClaimV1 (validator 0x00) and legacy Claim v0.5 (0x04) rejected.
  ensure (!(ClaimCmd.decodeRevealConstantInfoIxon (ByteArray.mk #[0xE6, 0x00, 0x06, 0x00] ++ payload)).isOk) "reveal accepted ClaimV1"
  ensure (!(ClaimCmd.decodeRevealConstantInfoIxon (ByteArray.mk #[0xE6, 0x04, 0x00] ++ payload)).isOk) "reveal accepted Claim v0.5"
  ensure (!(ClaimCmd.decodeRevealConstantInfoIxon (enc.set! 1 0xFF)).isOk) "reveal accepted dev version"
  ensure (!(ClaimCmd.decodeRevealConstantInfoIxon (enc.push 0x00)).isOk) "reveal accepted trailing byte"

private def checkBenchReport : IO Unit := do
  let b : CryptoMicroBenchReport :=
    { mode := 0x04, iters := 42, totalBytes := 4096, elapsedNs := 1000,
      mibPerSec := 4096, checksum := ByteArray.mk (Array.replicate 64 0x42) }
  let enc ← IO.ofExcept (CryptoMicroBenchReport.encode b)
  ensure (enc.size == 102) "bench size 102"
  let dec ← IO.ofExcept (CryptoMicroBenchReport.decode enc)
  ensure (dec == b) "bench round-trip"
  for k in ([0x00, 0x02, 0x04, 0x0D, 0xFF] : List UInt8) do
    ensure (!(CryptoMicroBenchReport.decode (enc.set! 4 k)).isOk) s!"bench accepted byte4={k}"
  ensure (!(CryptoMicroBenchReport.decode (enc.push 0x00)).isOk) "bench accepted trailing byte"

def runAll : IO Unit := do
  checkVerifyReport
  checkCatalogReport
  checkMarginReport
  checkRevealPreimage
  checkBenchReport
  IO.println "OK Tests.Ix.ToolReportTests: all E9 0F, E6, and E9 10 cross-variant checks passed"

end Tests.Ix.ToolReportTests

#print axioms Ix.Diagnostics.ToolReportKind.ofTag?_toTag
#print axioms Ix.Diagnostics.BenchReportKind.ofTag?_toTag
