import Ix.Cert.MultiStark.FixedTablesLowering
import Aiur.Tiling.Ixa
import Ix.Cert.MultiStark.OuterZkCompact
import Ix.Cli.StarkShrinker
import Ix.Cli.BatchVerifier
import Ix.Cli.BatchVerifierLean

/-! # The Lean mirror of Aiur's fixed tables against Rust's (`fixed-tables`)

`Ix.Cert.MultiStark.FixedTables` computes the fixed traces of a compiled Aiur program as
`aiur::trace::stark::tables::fixed_tables` does. Rust writes its fixed tables as text
(`crates/aiur/src/trace/stark/tests/fixed_tables.rs`); this entry compares them cell by cell:

* `crates/aiur/tests/fixtures/fixed-tables.{ixa,txt}`: maps sharing an input table, two row
  counts padded to powers of two, a unit table of one row and a map of empty tables;
* `crates/aiur/tests/fixtures/fixed-tables-key.{ixa,txt,vk}`: a program with one fixed table and
  its batch verifying key, on which the key consumer's check runs: the key's pinned system accepts
  the fixed traces (`fixedTraceOk`) and the key's commitment is their root (`fixedRoot`).

Every program is also checked to have the table shape `Source.shapeOk` decides, the hypothesis
under which `Ix.Cert.MultiStark.FixedTablesLowering` relates the fixed tables to the lowered
fixed-table circuits.

`IX_FIXED_TABLES_REAL=<package.ixa>:<tables.txt>:<key.vk>[,…]` compares the tables of other
programs (Rust's dumps: `AIUR_DUMP_FIXED_TABLES` in the Rust test) and runs the whole check of the
key consumer on their keys, with CertiFRI's bundled key checker. The package, dump and key must
come from the same build of the checkout under test; a key of another revision checks another
program. For the IxVM, verifier and aggregation programs of the current build,
`formal-keys --export <dir>` writes the keys and fixed sources and
`key-parity keycheck <program> <key> <source>` runs `ix verify`'s key check on them.

`IX_OUTER_PROOFS=<dir>` runs CertiFRI's strict compact verifiers (`OuterCompact.outerAcceptsStrict`) on the
outer proofs in `<dir>` (`stark_shrinker` test `export_small_outer_proofs`), and on each with one
proof byte changed.

`IX_OUTER_KEYS=<dir>` runs CertiFRI's bundled checkers of outer keys on the real transparent and
hiding outer keys and fixed traces in `<dir>` (`stark_shrinker` test `export_outer_keys_to_dir`).
-/

namespace Tests.Ix.FixedTables

open Ix.Cert.MultiStark Ix.Cert.MultiStark.FixedTables Cryptix.CertiFRI Cryptix.CertiFRI.P3

def fixtureDir : System.FilePath := "crates/aiur/tests/fixtures"

/-- Rust's dump: per table its height, width and rows. -/
def parseDump (s : String) : Except String (Array (Nat × Nat × Array (Array Nat))) := do
  let lines := (s.splitOn "\n").toArray
  unless lines[0]? == some "aiur-fixed-tables/1" do throw "not an aiur-fixed-tables/1 dump"
  let some count := lines[1]?.bind String.toNat? | throw "missing table count"
  let nums (l : String) : Except String (Array Nat) :=
    ((l.splitOn " ").filter (· != "")).toArray.mapM fun w =>
      match w.toNat? with | some n => pure n | none => throw s!"not a number: {w}"
  let mut i := 2
  let mut out := #[]
  for _ in [0:count] do
    let hw ← nums (lines.getD i "")
    let #[h, w] := hw | throw s!"line {i}: expected height and width"
    i := i + 1
    let mut rows := #[]
    if h != 0 then
      for _ in [0:h] do
        rows := rows.push (← nums (lines.getD i ""))
        i := i + 1
    out := out.push (h, w, rows)
  return out

/-- The source of a compiled package. -/
def sourceOf (bytes : ByteArray) : Except String Source := do
  let pkg ← Aiur.Tiling.Ixa.decodePackage (F := Nat) Goldilocks.order bytes
  return Source.ofBytecode pkg.program.bytecode

/-- The fixed tables of a compiled package. -/
def tablesOf (bytes : ByteArray) : Except String (Array Table) := do
  let pkg ← Aiur.Tiling.Ixa.decodePackage (F := Nat) Goldilocks.order bytes
  return (Source.ofBytecode pkg.program.bytecode).fixedTables

/-- A source in the little-endian `u64` encoding `Source.ofBytes` reads (the encoding of
`Ix.FormalProver.System.fixedSource`). -/
def sourceBytes (s : Source) : ByteArray := Id.run do
  let u64 (n : Nat) : ByteArray :=
    ⟨(List.range 8).toArray.map fun i => UInt8.ofNat (n >>> (8 * i))⟩
  let mut out := u64 s.tables.size
  for t in s.tables do
    let width := (t.getD 0 #[]).size
    out := out ++ u64 t.size ++ u64 width
    for row in t do
      for v in row do out := out ++ u64 v
  out := out ++ u64 s.maps.size
  for (i, o) in s.maps do out := out ++ u64 i ++ u64 o
  return out

/-- The cells where the mirror and Rust's dump differ, at most `limit` of them. -/
def differences (mine : Array Table) (rust : Array (Nat × Nat × Array (Array Nat)))
    (limit : Nat := 10) : Array String := Id.run do
  let mut out := #[]
  if mine.size != rust.size then
    out := out.push s!"{mine.size} tables, Rust has {rust.size}"
  for k in [0:min mine.size rust.size] do
    let t := mine[k]!
    let (h, w, rows) := rust[k]!
    if t.height != h || t.width != w || t.rows.size != rows.size then
      out := out.push s!"table {k}: {t.height}×{t.width} with {t.rows.size} rows, Rust {h}×{w} \
        with {rows.size} rows"
    else
      for r in [0:rows.size] do
        let mineRow := t.rows[r]!.map Goldilocks.toNat
        if mineRow != rows[r]! && out.size < limit then
          out := out.push s!"table {k} row {r}: {mineRow}, Rust {rows[r]!}"
  return out

/-- The words of a digest. -/
def words (d : Digest) : List UInt32 := [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

/-- Compare the mirror with the dump; with a key, run the shape check of the fixed traces and,
when `root` is set, the whole check of the key consumer. -/
def checkProgram (label : String) (package dump : System.FilePath) (key? : Option System.FilePath)
    (root : Bool) (checker : Bool := false) : IO (Array String) := do
  let t0 ← IO.monoMsNow
  let tables ← IO.ofExcept (tablesOf (← IO.FS.readBinFile package))
  let rust ← IO.ofExcept (parseDump (← IO.FS.readFile dump))
  let mut failures := (differences tables rust).map (s!"{label}: " ++ ·)
  let source ← IO.ofExcept (sourceOf (← IO.FS.readBinFile package))
  let shape := source.shapeOk
  IO.println s!"[fixed-tables] {label}: shapeOk {shape}"
  unless shape do
    failures := failures.push s!"{label}: a map's tables have rows of the wrong width (shapeOk)"
  IO.println s!"[fixed-tables] {label}: {tables.size} tables \
    {tables.map fun t => (t.height, t.width)}, compared with Rust in {(← IO.monoMsNow) - t0} ms"
  if let some keyPath := key? then
    let keyBytes ← IO.FS.readBinFile keyPath
    let some key := Cryptix.CertiFRI.P3.Wire.decodeKey keyBytes
      | return failures.push s!"{label}: the key does not decode"
    let some sys := key.toPinnedSystem
      | return failures.push s!"{label}: the key has no pinned system"
    let T := fixedTrace sys tables
    let shape := Exec.Stark.fixedTraceOk sys T
    IO.println s!"[fixed-tables] {label}: fixedTraceOk {shape}"
    unless shape do failures := failures.push s!"{label}: fixedTraceOk rejects the fixed traces"
    if root then
      let t1 ← IO.monoMsNow
      let r ← IO.lazyPure fun _ => FixedKeygen.fixedRoot sys T
      let ms := (← IO.monoMsNow) - t1
      let commit := (key.preprocessedCommit.getD #[]).toList.map words
      IO.println s!"[fixed-tables] {label}: fixedRoot {words r} in {ms} ms; the key commits to \
        {commit}"
      unless fixedCheck key T do
        failures := failures.push s!"{label}: the key does not commit to the root of the traces"
    if checker then
      let t2 ← IO.monoMsNow
      let ok ← IO.lazyPure fun _ =>
        (Pinned.aiurProfile key).keyChecksPinnedImported .binary keyBytes T false true
      IO.println s!"[fixed-tables] {label}: keyChecksPinnedImported {ok} in \
        {(← IO.monoMsNow) - t2} ms"
      unless ok do failures := failures.push s!"{label}: CertiFRI's key checker rejects the key"
      let src ← IO.ofExcept (sourceOf (← IO.FS.readBinFile package))
      let t3 ← IO.monoMsNow
      let pkc ← IO.lazyPure fun _ => programKeyCheck keyBytes (sourceBytes src)
      IO.println s!"[fixed-tables] {label}: programKeyCheck {pkc} in {(← IO.monoMsNow) - t3} ms"
      unless pkc do failures := failures.push s!"{label}: ix verify's key check rejects the key"
  return failures

/-- The outer proofs in `dir` (`*.inputs.bin`: the inputs of `stark_shrinker::OuterProofInputs`
without a banner): CertiFRI's compact verifiers accept each, and reject it with one proof byte
changed. -/
def checkOuterProofs (dir : System.FilePath) : IO (Array String) := do
  let mut failures := #[]
  for entry in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    unless entry.fileName.endsWith ".inputs.bin" do continue
    let raw ← IO.FS.readBinFile entry.path
    let o ← match Ix.Cli.StarkShrinker.OuterInputs.parse (ByteArray.mk #[0, 0, 0, 0] ++ raw) with
      | some (_, o) => pure o
      | none =>
        failures := failures.push s!"{entry.fileName}: malformed inputs"
        continue
    let t0 ← IO.monoMsNow
    let ok ← IO.lazyPure fun _ =>
      OuterCompact.outerAcceptsStrict o.zk o.profile o.key o.claims o.proof
    let mid := o.proof.size / 2
    let tampered := o.proof.set! mid (o.proof.get! mid ^^^ 1)
    let bad ← IO.lazyPure fun _ =>
      OuterCompact.outerAcceptsStrict o.zk o.profile o.key o.claims tampered
    IO.println s!"[fixed-tables] {entry.fileName}: zk {o.zk} profile {o.profile} accepts {ok}, \
      tampered accepts {bad}, {(← IO.monoMsNow) - t0} ms"
    let keyOk ← IO.lazyPure fun _ => OuterCompact.outerKeyChecks o.zk o.profile o.key o.fixed
    IO.println s!"[fixed-tables] {entry.fileName}: outerKeyChecks {keyOk}"
    unless ok do failures := failures.push s!"{entry.fileName}: the Lean outer verifier rejects"
    if bad then failures := failures.push s!"{entry.fileName}: a tampered proof is accepted"
  return failures

/-- `n` as eight little-endian bytes. -/
def u64le (n : Nat) : ByteArray := ⟨(List.range 8).toArray.map fun i => UInt8.ofNat (n >>> (8 * i))⟩

/-- The outer claim checks (`OuterCompact.outerClaimOk`, `BatchVerifierLean.outerClaimOkWideCompatWithEntry`,
and `BatchVerifierLean.outerClaimOkTiling2CheckedAdapter`) accept valid 1-hop direct, 1-hop wide
and chunked `CompressWrap`, and 8-hop `LeanTiling2V1` chained claims, and reject tampered
statement digests or hop pins. -/
def checkOuterClaim : IO (Array String) := do
  let innerVk : ByteArray := ⟨(List.range 32).toArray.map UInt8.ofNat⟩
  let stmt : ByteArray := ⟨(List.range 32).toArray.map fun i => UInt8.ofNat (200 + i)⟩
  let words := [1, 7] ++ OuterCompact.digestWords innerVk ++ OuterCompact.digestWords stmt
  let claims := words.foldl (fun b w => b ++ u64le w) (u64le 1 ++ u64le words.length)
  let ok := OuterCompact.outerClaimOk claims innerVk stmt
  let other := OuterCompact.outerClaimOk claims innerVk (stmt.set! 0 0)
  let badPinnedEntry := Ix.Cli.BatchVerifierLean.outerClaimOkWideCompatWithEntry
    Ix.Cert.ProgramBridge.recursionEntryIndex claims innerVk stmt
  let okEntryDirect := Ix.Cli.BatchVerifierLean.outerClaimOkWideCompatWithEntry 7 claims innerVk stmt
  let badEntryDirect := Ix.Cli.BatchVerifierLean.outerClaimOkWideCompatWithEntry 8 claims innerVk stmt
  -- 1-hop wide `CompressWrap::verify_root`
  let cwWords := [1, 9] ++ OuterCompact.compressWrapStatementArgs innerVk stmt
  let cwClaims := cwWords.foldl (fun b w => b ++ u64le w) (u64le 1 ++ u64le cwWords.length)
  let badCwWide := Ix.Cli.BatchVerifierLean.outerClaimOkWideCompatWithEntry 9 cwClaims innerVk (stmt.set! 0 0)
  let okEntryCw := Ix.Cli.BatchVerifierLean.outerClaimOkWideCompatWithEntry 9 cwClaims innerVk stmt
  let badEntryCw := Ix.Cli.BatchVerifierLean.outerClaimOkWideCompatWithEntry 10 cwClaims innerVk stmt
  -- 1-hop chunked W=8 `CompressWrap::verify_root`
  let specW8 : OuterCompact.Tiling2ClaimSpec := {
    shardWidth := 8
    requestTemplate := #[
      #[100, 7, 0, 0, 0, 0, 0, 0],
      #[101, 7, 0, 0, 0, 0, 0, 0],
      #[102, 7, 0, 0, 0, 0, 0, 0]
    ]
  }
  let serRows (rows : Array (Array Nat)) : ByteArray :=
    rows.foldl (fun acc r => r.foldl (fun a w => a ++ u64le w) (acc ++ u64le r.size)) (u64le rows.size)
  let cwChunkRows := (OuterCompact.tiling2EncodeClaims specW8
    (OuterCompact.compressWrapStatementArgs innerVk stmt)).getD #[]
  let cwChunkClaims := serRows cwChunkRows
  let bvMeta : Ix.Cli.BatchVerifier.OuterTiling2ClaimCheck := {
    spec := { shardWidth := specW8.shardWidth, requestTemplate := specW8.requestTemplate }
    statementRoot := true
  }
  let okCwChunk := Ix.Cli.BatchVerifierLean.outerClaimOkTiling2CheckedAdapter bvMeta cwChunkClaims innerVk stmt
  let badCwChunk := Ix.Cli.BatchVerifierLean.outerClaimOkTiling2CheckedAdapter bvMeta cwChunkClaims innerVk (stmt.set! 0 0)
  -- 8-hop `LeanTiling2V1` checked adapter (`outerClaimOkTiling2Checked`)
  let hopPins8 : List OuterCompact.OuterHopPin :=
    (List.range 7).map fun i =>
      { vkDigest := ⟨Array.replicate 32 (UInt8.ofNat (0x10 + i))⟩
        entryCallChannel := 1
        entryFnIndex := i }
  let args8 := (OuterCompact.tiling2ExpectedArgs true hopPins8 innerVk stmt).getD []
  let rows8 := (OuterCompact.tiling2EncodeClaims specW8 args8).getD #[]
  let claims8 := serRows rows8
  let bvMeta8 : Ix.Cli.BatchVerifier.OuterTiling2ClaimCheck := {
    spec := { shardWidth := specW8.shardWidth, requestTemplate := specW8.requestTemplate }
    statementRoot := true
    hopPins := hopPins8.map fun hp =>
      { vkDigest := hp.vkDigest
        entryCallChannel := hp.entryCallChannel
        entryFnIndex := hp.entryFnIndex }
  }
  let ok8Hop := Ix.Cli.BatchVerifierLean.outerClaimOkTiling2CheckedAdapter bvMeta8 claims8 innerVk stmt
  let bad8Hop := Ix.Cli.BatchVerifierLean.outerClaimOkTiling2CheckedAdapter bvMeta8 claims8 innerVk (stmt.set! 0 0)
  IO.println s!"[fixed-tables] outer claim check: direct {ok}/{!other}/{!badPinnedEntry}, \
    cwWide {okEntryCw}/{!badCwWide}, cwChunk {okCwChunk}/{!badCwChunk}, 8hop {ok8Hop}/{!bad8Hop}"
  return if ok && !other && !badPinnedEntry && okEntryDirect && !badEntryDirect &&
      !badCwWide && okEntryCw && !badEntryCw && okCwChunk && !badCwChunk &&
      ok8Hop && !bad8Hop then #[]
    else #["the outer claim check does not bind the digests"]

/-- The real outer keys in `dir` (`stark_shrinker` test `export_outer_keys_to_dir`:
`<mode>-<profile>.key.bin` and `.fixed.bin`): CertiFRI's bundled checkers of outer
keys (`OuterCompact.outerKeyChecks`) on each transparent and hiding key and its fixed traces. -/
def checkOuterKeys (dir : System.FilePath) : IO (Array String) := do
  let mut failures := #[]
  let keys := [false, true].flatMap fun zk => ["balanced", "fast", "compact"].map (zk, ·)
  for (zk, profile) in keys do
    let stem := s!"stark{if zk then "-zk" else ""}-{profile}"
    let key ← IO.FS.readBinFile (dir / s!"{stem}.key.bin")
    let some (digest, entry) ← IO.lazyPure fun _ => Ix.Cli.BatchVerifierLean.deriveWideKey zk key
      | failures := failures.push s!"{stem}: Lean did not decode the exported outer key"
        continue
    let pin ← IO.ofExcept (Ix.Cli.StarkShrinker.widePin Ix.Cli.StarkShrinker.pinText zk profile)
    unless entry == Ix.Cert.ProgramBridge.recursionEntryIndex && digest == pin do
      failures := failures.push s!"{stem}: wrong wide outer key digest or entry"
    let fixed ← IO.FS.readBinFile (dir / s!"{stem}.fixed.bin")
    let t0 ← IO.monoMsNow
    let ok ← IO.lazyPure fun _ => OuterCompact.outerKeyChecks zk profile key fixed
    IO.println s!"[fixed-tables] {stem}: outerKeyChecks {ok} in {(← IO.monoMsNow) - t0} ms"
    unless ok do failures := failures.push s!"{stem}: CertiFRI's outer key checker rejects the key"
    -- `ix verify` fails closed: fixed traces other than those the key commits to, and a program
    -- without the key check, are refused before anything is accepted.
    let cfgOk : Ix.Cli.BatchVerifier.Config := {
      mode := .lean
      hooks := {
        outerChecker? := some fun _ _ _ _ _ => true
        outerClaimWideChecker? := some fun _ _ _ _ => true
        outerKeyChecker? := some OuterCompact.outerKeyChecks
      }
    }
    let mid := 4 + (fixed.size - 4) / 2
    let tampered := fixed.set! mid (fixed.get! mid ^^^ 1)
    let refused ← try
        Ix.Cli.BatchVerifier.checkOuter stem zk profile key .empty .empty tampered .empty .empty
          (expectedWideEntry? := some 0) (cfg := cfgOk)
        pure false
      catch _ => pure true
    IO.println s!"[fixed-tables] {stem}: ix verify refuses changed fixed traces {refused}"
    unless refused do failures := failures.push s!"{stem}: changed fixed traces are accepted"
    let cfgNoKey : Ix.Cli.BatchVerifier.Config := {
      mode := .lean
      hooks := { cfgOk.hooks with outerKeyChecker? := none }
    }
    let refusedNone ← try
        Ix.Cli.BatchVerifier.checkOuter stem zk profile key .empty .empty fixed .empty .empty
          (expectedWideEntry? := some 0) (cfg := cfgNoKey)
        pure false
      catch _ => pure true
    IO.println s!"[fixed-tables] {stem}: ix verify refuses without a key check {refusedNone}"
    unless refusedNone do failures := failures.push s!"{stem}: accepted without a key check"
  return failures

def run : IO UInt32 := do
  let mut failures ← checkProgram "fixed-tables" (fixtureDir / "fixed-tables.ixa")
    (fixtureDir / "fixed-tables.txt") none false
  failures := failures ++ (← checkProgram "fixed-tables-key" (fixtureDir / "fixed-tables-key.ixa")
    (fixtureDir / "fixed-tables-key.txt") (some (fixtureDir / "fixed-tables-key.vk")) true)
  let real := (← IO.getEnv "IX_FIXED_TABLES_REAL").getD ""
  for spec in (real.splitOn ",").filter (· != "") do
    let [pkg, dump, key] := spec.splitOn ":"
      | IO.eprintln "[fixed-tables] IX_FIXED_TABLES_REAL: expected package:tables:key"; return 1
    failures := failures ++ (← checkProgram pkg pkg dump (some key) true (checker := true))
  failures := failures ++ (← checkOuterClaim)
  if let some dir := (← IO.getEnv "IX_OUTER_PROOFS") then
    failures := failures ++ (← checkOuterProofs dir)
  if let some dir := (← IO.getEnv "IX_OUTER_KEYS") then
    failures := failures ++ (← checkOuterKeys dir)
  for f in failures do IO.eprintln s!"[fixed-tables] {f}"
  return if failures.isEmpty then 0 else 1

end Tests.Ix.FixedTables
