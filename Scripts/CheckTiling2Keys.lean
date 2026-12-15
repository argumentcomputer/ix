import Ix.Cert.MultiStark.StarkKey

/-!
# What the next hop's batch verifier admits for a tiling2 key (`Scripts/CheckTiling2Keys.lean`)

A pinned tiling2 hop of the multi-hop theorems is modelled with one shard and no boundary message
(`ShippedMixedStrictPinnedHop.hS1`, `.hM0`). The verifier of such a hop's proofs is the next hop's
circuit, `StarkVerifierOuterHop.verify_batch`, which by itself admits 1 to 2^16 shards. It forces
exactly one shard when the key has a circuit classed as an unsegmented ROM
(`assert_unsegmented_rom_shards_ok`), and it admits closure messages only at the key's canonical
MEMSEG and ROM widths (`assert_closure_widths_ok`).

For each key file this script evaluates the Lean predicates those assertions mirror and prints

* `single_shard`: `StarkKey.systemHasUnsegmentedRom sys`;
* `no_closure_widths`: no circuit has a MEMSEG width or a ROM width
  (`AdmissionSpec.circuitMemsegWidth?`, `circuitRomWidth?`), and the system has no forbidden MEMSEG;

and exits 0 exactly when both hold for every key. It reads only the key bytes. That the circuit's
assertions are these predicates is by reading the circuit source, not a theorem.

```
lake env lean --run Scripts/CheckTiling2Keys.lean <key file>…
```
-/

open Ix.Cert.MultiStark Ix.Cert.MultiStark.StarkKey

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: CheckTiling2Keys.lean <key file>…"
    return 2
  let mut ok := true
  for f in args do
    let bytes ← IO.FS.readBinFile f
    match decodeRaw bytes with
    | .error e =>
      IO.println s!"{f}: decode=false ({e})"
      ok := false
    | .ok sys =>
      let single := systemHasUnsegmentedRom sys
      let memseg := sys.circuits.map fun c => AdmissionSpec.circuitMemsegWidth? c.toAdmissionView
      let rom := sys.circuits.map fun c => AdmissionSpec.circuitRomWidth? c.toAdmissionView
      let forbidden :=
        AdmissionSpec.systemHasForbiddenMemseg (sys.circuits.map (·.toAdmissionView))
      let noWidths := memseg.all (·.isNone) && rom.all (·.isNone) && !forbidden
      IO.println s!"{f}: bytes={bytes.size} circuits={sys.circuits.size} \
        single_shard={single} no_closure_widths={noWidths} \
        (memsegWidths={memseg} romWidths={rom} forbiddenMemseg={forbidden})"
      if !(single && noWidths) then ok := false
  IO.println (if ok then "tiling2-keys: all checks passed" else "tiling2-keys: FAILED")
  return if ok then 0 else 1
