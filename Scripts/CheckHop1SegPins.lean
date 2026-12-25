import Ix.Cert.ProgramBridge.SegOuterProfile
import Cryptix.CertiFRI.P3.Blake3

/-!
# The key-only hypotheses of the segmented first hop (`Scripts/CheckHop1SegPins.lean`)

A check on key bytes, no proofs. For the verifying key in a file (hop 1 of the shipped
`lean-tiling2-v1` ladder: `stage1-compact/hop1/root-vk.bin` of a bundle build, or the key a Lean
derivation writes) it evaluates the conjuncts of
`Profile.keyChecksPinnedImported .ultraZk vkBytes T false true` that read the key and not the
fixed traces `T`, at the profile `Ix.Cert.ProgramBridge.segHopProfile` (at most `2 ^ 16` shards,
the row budget of list bound `10`):

* `decodeKey`, `Key.toPinnedSystem`;
* `wire`: `key.wireOk && key.check`;
* `pinnedSysOk`: `KeyChecks.pinnedSysOk P .ultraZk sys false true` (the preset's FRI parameters,
  `sys.admissible`, `Admissible.pinningOk` at list bound `10` on the profile's bounds,
  `mainWidthOk`, `constraintsPlainOk`), with its conjuncts printed one by one;
* `pinnedGateOk`: `KeyChecks.pinnedGateOk P sys`;
* `shards`: `P.bounds.shards ≤ 2 ^ 16` (`segHopProfile_shards_le` proves it; printed for the
  record);
* `keyHasUnsegmentedRom`, `keyHasForbiddenMemseg` (the key fields of the message policy).

The two conjuncts that read the fixed traces (`fixedTraceOk sys T` and the commitment being
`fixedRoot sys T`) need the derivation of the key and are not evaluated here.

Usage, interpreted against a built tree:

    lean --run Scripts/CheckHop1SegPins.lean <key bytes file> [expected blake3 hex]

Exit code `0` if and only if every check printed as a requirement passes, `1` otherwise, `2` on
a usage or decoding error.
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark (System Profile Preset)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.ProgramBridge

namespace CheckHop1SegPins

def hexList (l : List UInt8) : String :=
  String.join (l.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

def run (path : String) (expect : Option String) : IO UInt32 := do
  let out ← IO.getStdout
  let bytes ← IO.FS.readBinFile path
  let dig := hexList (blake3 bytes).toList
  IO.println s!"file: {path} ({bytes.size} bytes)"
  IO.println s!"blake3: {dig}"
  if let some e := expect then
    if e != dig then
      IO.eprintln s!"digest mismatch: expected {e}"
      return 1
  let some key := decodeKey bytes
    | IO.eprintln "the bytes do not decode as a key (Cryptix.CertiFRI.P3.Wire.decodeKey)"; return 2
  let some sys := key.toPinnedSystem
    | IO.eprintln "the key has no pinned system (Key.toPinnedSystem)"; return 2
  IO.println s!"circuits: {sys.circuits.size} maxLogDegree: {sys.maxLogDegree} \
    logBlowup: {sys.fri.logBlowup} numQueries: {sys.fri.numQueries}"
  let fixed := (List.range key.circuits.size).filterMap fun i =>
    match key.circuits[i]? with
    | some c =>
      if c.preprocessedHeight != 0 then some (i, c.preprocessedWidth, c.preprocessedHeight)
      else none
    | none => none
  let cells := (fixed.map fun (_, w, h) => w * h).sum
  let maxHeight := fixed.foldl (fun m (_, _, h) => max m h) 0
  IO.println s!"fixed traces: {fixed.length} circuits, committed cells={cells}, \
    extended cells={cells * 2 ^ sys.fri.logBlowup}, max height={maxHeight}, \
    commitment={key.preprocessedCommit.map (·.size)}"
  for (i, w, h) in fixed do
    IO.println s!"  fixed circuit[{i}]: width={w} height={h}"
  out.flush
  let P := segHopProfile key sys
  let B := P.bounds
  IO.println s!"bounds: shards={B.shards} claims={B.claims} messages={B.messages} len={B.len} \
    rows={B.rows} lookupRows={B.lookupRows}"
  let shardsOk := decide (B.shards ≤ 2 ^ 16)
  IO.println s!"shards={shardsOk}"
  let unseg := keyHasUnsegmentedRom key
  let memseg := keyHasForbiddenMemseg key
  IO.println s!"keyHasUnsegmentedRom={unseg} keyHasForbiddenMemseg={memseg}"
  out.flush
  let t0 ← IO.monoMsNow
  let wireOk := key.wireOk && key.check
  IO.println s!"wire={wireOk} ({(← IO.monoMsNow) - t0} ms)"
  out.flush
  let L := Preset.ultraZk.listBound
  let p := Goldilocks.order
  let t1 ← IO.monoMsNow
  let friOk := Preset.ultraZk.friOk P
  let admissible := sys.admissible
  IO.println s!"friOk={friOk} admissible={admissible} ({(← IO.monoMsNow) - t1} ms)"
  out.flush
  let t2 ← IO.monoMsNow
  let cb := Stark.Admissible.constraintBound sys 3
  let zb := Stark.Admissible.zetaBound sys
  let cob := Stark.Admissible.cosetBound sys
  let rib := Stark.Admissible.rowItemBound B
  let lb := Stark.Admissible.lenBound sys B
  let r1 := Stark.Admissible.securityOk p 3 (L * (cb - 1))
  let r2 := Stark.Admissible.securityOk p 3 (L * zb + cob)
  let r3 := Stark.Admissible.securityOk p 3 (L * (L - 1) / 2 * B.rows)
  let r4 := Stark.Admissible.securityOk p 3 (2 * rib)
  let r5 := Stark.Admissible.securityOk p 3 (2 * rib * lb)
  let r6 := decide (Stark.Admissible.boundsMax sys B < p)
  IO.println s!"pinning rounds at L={L}: constraint={r1} (constraintBound={cb}) \
    zeta={r2} (zetaBound={zb} cosetBound={cob}) z0={r3} lookup={r4} (rowItemBound={rib}) \
    lookupLen={r5} (lenBound={lb}) boundsMax={r6} roundBudget={roundBudget} \
    ({(← IO.monoMsNow) - t2} ms)"
  out.flush
  let t3 ← IO.monoMsNow
  let pinningOk := Stark.Admissible.pinningOk p 3 L B sys
  let mainWidthOk := Stark.Admissible.mainWidthOk sys
  let plainOk := Stark.Admissible.constraintsPlainOk sys
  IO.println s!"pinningOk={pinningOk} mainWidthOk={mainWidthOk} constraintsPlainOk={plainOk} \
    ({(← IO.monoMsNow) - t3} ms)"
  out.flush
  let sysOk := Stark.KeyChecks.pinnedSysOk P .ultraZk sys false true
  let gateOk := Stark.KeyChecks.pinnedGateOk P sys
  IO.println s!"pinnedSysOk={sysOk} pinnedGateOk={gateOk}"
  let ok := shardsOk && wireOk && sysOk && gateOk && !memseg
  IO.println (if ok then "hop1-seg-pins: the key-only checks passed"
    else "hop1-seg-pins: FAILED (see the lines above)")
  return if ok then 0 else 1

end CheckHop1SegPins

def main (args : List String) : IO UInt32 :=
  match args with
  | [path] => CheckHop1SegPins.run path none
  | [path, expect] => CheckHop1SegPins.run path (some expect)
  | _ => do
    IO.eprintln "usage: CheckHop1SegPins <key bytes file> [expected blake3 hex]"
    return 2
