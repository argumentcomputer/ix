import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Compression.Refine.Core
import Ix.Cert.ProgramBridge.Tiling2Check.Compose
import Ix.Cert.ProgramBridge.OuterTiling2Key
import Ix.Cert.ProgramBridge.SegOuterProfile
import Ix.Cert.MultiStark.StarkKey
import Lean.Data.Json

/-!
# The run hypotheses of a tiling2 hop of the shipped ladder (`Scripts/CheckTiling2Links.lean`)

`Refine.EndToEnd.ShippedLadderComposedE2E` states the four-hop ladder with every hypothesis of
hops 2 to 4 a Boolean equal to `true`, or an equation naming the function that computes a value
(`tiling2PinnedHop_of_run`, `tiling2TransparentHop_of_run`). For one hop, given

* `--key`: the hop's verifying key bytes (`vkBytes`),
* `--pred`: the previous hop's key bytes (`predKey`; the program is `FixedHopKey.program predKey`),
* `--input`: the hop's tiling input (`ix-tiling-v2-input-2`, `outer-optb.input.json` of the
  bundle),

this runner computes the values (the preparation, `buildTiling2Mixed`, `decodeKey`, the system)
and prints one line per Boolean, named as the hypothesis it is:

| line | hypothesis | term |
|---|---|---|
| `hsz` | `hsz` | `decide (predKey.size < 2 ^ 64)` |
| `matches` | `hmb` | `==` on the prepared program and tables |
| `entry` | `hfind`, `hres` | `prep.find? rootEntry` and the resolved name |
| `build` | `hE` | `buildTiling2Mixed source [rootEntry] input` returns `.ok`, `input` the file's with `withKeyRows (tiling2KeyHeight sys)` |
| `retained` | `hret` | `tiling2RetainedOkB Refine.retainedNames E.base` |
| `decode`, `system` | `hdec`, `hsys` | `decodeKey`, `toPinnedSystem` (pinned) or `toSystem` (terminal) |
| `wire` | `hw`, `hck` | `key.wireOk && key.check` (pinned) |
| `bounds` | `hB` | `tiling2MixedBoundsB sys E.base E.wideUnits.length` |
| `sem` | `hSem` | `tiling2SemClosedB sys E` |
| `profile`, `pinnedSysOk`, `pinnedGateOk` | `hprof`, `hsysOk`, `hgate` | at `tiling2HopProfile key sys`, `.ultraZk` (pinned) |
| `outerProfileStrict`, `outerPreset`, `keyCheck` | `hP`, `hpre`, `hk` | at `--terminal <profile>` |
| `root` | `hroot` | `tiling2ExportRootB {} sys key.preprocessedCommit E`; only with `--root` |

`root` is a compiled-run line (2^28-row columns at the shipped sizes; lane `t2fixed` estimates
about 3 h and 150 GB for a hop-4 key). For hop 4 it is lane `t2fixed`'s
`Scripts/CheckTiling2FixedRoot.lean`, which evaluates the same two conjuncts (`tiling2FastOkB`
and `tiling2FixedRootB` with the fast columns) on the same `E`; do not pass `--root` there.

And, not hypotheses of the hop, for reading the result: `shape`, `pow2` and `fastOk` (cheap
conjuncts of `root`), the admission lines of `Scripts/CheckTiling2Keys.lean` (`single_shard`,
`no_closure_widths`: why a pinned hop is modelled with one shard and no message), and the BLAKE3
digests of both key files (the live event of the ladder ties hops by them).

**The wide units' rows.** The keygen pads every wide circuit to a power of two and writes the row
id `key_base + r` on every row (`crates/stark-shrinker/src/tiling2_backend.rs:3866`, `:4028`), so
the theorem's `input` is the bundle's file with each wide unit's `rows` set to the key's height of
its circuit (`Tiling2Input.withKeyRows`); key bases still advance by `cap`. The builder then holds
`checkMixed`, `capacity`, `lookups` and `parts` on the padded rows (it returns `.ok` only if they
hold); the runner prints their values. Lane `t2fixed`'s root runner must build `E` from the same
input.

**The profile of a pinned hop (hops 2 and 3).** The composed theorem holds for every profile
`Pf` that passes `hprof`, `hsysOk`, `hgate`. The runner evaluates them at
`Ix.Cert.ProgramBridge.tiling2HopProfile key sys` and `.ultraZk` with `balance = false`
(`Tiling2Check/Compose.lean`: lane `hop1seg`'s `segHopProfile` of the same in-circuit verifier,
at one shard, no message, inactive fixed tables rejected; `hprof` is proved there,
`tiling2HopProfile_profileB`). That this profile is what the next hop's circuit checks is by
reading the circuit, not a theorem.

**Cross-check (`--layout`).** With the bundle's `layout.json` for the hop, one line compares the
builder's width, shard count, offsets, bus entries, wide-unit chips and compact `n_fixed` with the
layout's (lane `t2sem` evaluated `mixedSemClosedB` on the layout's values). Not a hypothesis.

Exit code `0` when every line evaluated is `true` and `root` was evaluated; `1` when a line is
`false`; `2` on a usage error or when `root` was not evaluated (all else `true`).

Interpreted, from the repository root (the program lives in `IxCCAiur`):

```
lake -d IxCCAiur env lean --run Scripts/CheckTiling2Links.lean \
  --key <hop vk> --pred <previous hop vk> --input <outer-optb.input.json> \
  [--layout <layout.json>] [--terminal compact] [--root]
```
-/

open Aiur
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.ProgramBridge

namespace CheckTiling2Links

def hexBytes (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

/-- One entry `[tag, sub, code, short]` of a layout's `buses` (as `Tiling2Check/Run.lean`). -/
def parseBus (e : Lean.Json) : Except String ((Fp × Fp) × ℕ × Bool) := do
  let a ← e.getArr?
  let num (i : ℕ) : Except String ℕ := do
    let s ← (← e.getArrVal? i).getStr?
    match s.toNat? with
    | some v => pure v
    | none => .error s!"bus entry: not a number: {s}"
  unless a.size = 4 do .error s!"bus entry of {a.size} fields"
  let tag ← num 0
  let sub ← num 1
  let code ← num 2
  let short ← (← e.getArrVal? 3).getBool?
  return (((tag : Fp), (sub : Fp)), code, short)

/-- The layout's numbers the cross-check compares: width, shards, offsets, buses, wide chips,
compact `n_fixed`. -/
def layoutValues (j : Lean.Json) :
    Except String (ℕ × ℕ × ℕ × ℕ × List ((Fp × Fp) × ℕ × Bool) × List String × List ℕ) := do
  let nat (k : String) : Except String ℕ := do (← j.getObjVal? k).getNat?
  let buses ← (← (← j.getObjVal? "buses").getArr?).toList.mapM parseBus
  let wide ← match j.getObjVal? "wide_units" with
    | .ok w => (← w.getArr?).toList.mapM fun u => do (← u.getObjVal? "chip").getStr?
    | .error _ => pure []
  let nFixed ← (← (← j.getObjVal? "compact").getArr?).toList.mapM fun c => do
    (← c.getObjVal? "n_fixed").getNat?
  return (← nat "width", ← nat "shards", ← nat "labels_per_shard", ← nat "ids_per_shard", buses,
    wide, nFixed)

structure Args where
  key : Option String := none
  pred : Option String := none
  input : Option String := none
  layout : Option String := none
  terminal : Option String := none
  root : Bool := false

def parseArgs : List String → Args → Option Args
  | [], a => some a
  | "--key" :: f :: r, a => parseArgs r { a with key := some f }
  | "--pred" :: f :: r, a => parseArgs r { a with pred := some f }
  | "--input" :: f :: r, a => parseArgs r { a with input := some f }
  | "--layout" :: f :: r, a => parseArgs r { a with layout := some f }
  | "--terminal" :: p :: r, a => parseArgs r { a with terminal := some p }
  | "--root" :: r, a => parseArgs r { a with root := true }
  | _, _ => none

/-- Print a line `name=value` and return the value. -/
def line (name : String) (v : Bool) (extra : String := "") : IO Bool := do
  IO.println s!"{name}={v}{if extra.isEmpty then "" else " " ++ extra}"
  (← IO.getStdout).flush
  return v

def run (keyFile predFile inputFile : String) (a : Args) : IO UInt32 := do
  let vk ← IO.FS.readBinFile keyFile
  let pred ← IO.FS.readBinFile predFile
  IO.println s!"key {keyFile}: bytes={vk.size} blake3={hexBytes (Cryptix.CertiFRI.P3.blake3 vk)}"
  IO.println s!"pred {predFile}: bytes={pred.size} blake3={hexBytes (Cryptix.CertiFRI.P3.blake3 pred)}"
  let input ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile inputFile)).bind
    Tiling2Input.ofJson)
  IO.println s!"input {inputFile}: width={input.width} shards={input.shards} \
    circuits={input.circuits.length} wide={input.wide.length} rom={input.rom.length}"
  let mut ok := true
  ok := (← line "hsz" (decide (pred.size < 2 ^ 64))) && ok
  let entry := MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
  let prog := MultiStark.StarkShrinkNarrow.FixedHopKey.program pred
  let t0 ← IO.monoMsNow
  let prep ← match ← IO.lazyPure fun _ => Modules.prepareWithKey ZMod.val prog [entry] with
    | .ok p => pure p
    | .error e => IO.println s!"prepare=false ({e})"; return 1
  let source := prep.environment.source
  IO.println s!"prepare: {(← IO.monoMsNow) - t0} ms"
  ok := (← line "matches" (source.program == Refine.Outer.NarrowFixedHop.program pred &&
    source.tables == Refine.Outer.NarrowFixedHop.coreTables pred)) && ok
  ok := (← line "entry" (match prep.find? entry with
    | some sel => sel.resolved.name == entry
    | none => false)) && ok
  -- The key first: the wide units' row counts are the key's heights (`withKeyRows`).
  let some key := decodeKey vk
    | IO.println "decode=false"; return 1
  ok := (← line "decode" true s!"(circuits={key.circuits.size} \
    stage1Pinning={key.params.stage1Pinning})") && ok
  let sys? := if a.terminal.isSome then key.toSystem else key.toPinnedSystem
  let some sys := sys?
    | IO.println s!"system=false ({if a.terminal.isSome then "toSystem" else "toPinnedSystem"})"
      return 1
  ok := (← line "system" true s!"(circuits={sys.circuits.size} logBlowup={sys.fri.logBlowup})")
    && ok
  let input := input.withKeyRows (tiling2KeyHeight sys)
  IO.println s!"(input) wide rows from the key (withKeyRows): \
    {input.wide.map fun x => (x.cap, x.rows.getD x.cap)} (cap, rows)"
  let t1 ← IO.monoMsNow
  let E ← match ← IO.lazyPure fun _ => buildTiling2Mixed source [entry] input with
    | .ok E => pure E
    | .error e => IO.println s!"build=false ({e})"; return 1
  ok := (← line "build" true s!"({(← IO.monoMsNow) - t1} ms; shards={E.base.S.shards.length} \
    width={E.base.S.width} wide={E.wideUnits.length} tables={E.base.tables.length} \
    buses={E.base.S.buses.length} labelsPer={tiling2LabelsPer E.base.S} \
    idsPer={tiling2IdsPer E.base.S})") && ok
  ok := (← line "retained" (tiling2RetainedOkB Refine.retainedNames E.base)) && ok
  if let some lf := a.layout then
    match (Lean.Json.parse (← IO.FS.readFile lf)).bind layoutValues with
    | .error e => IO.println s!"(cross-check) layout {lf}: unreadable ({e})"
    | .ok (W, n, lp, ip, buses, wide, nFixed) =>
      IO.println s!"(cross-check with {lf}, not a hypothesis) width={E.base.S.width == W} \
        shards={E.base.S.shards.length == n} labelsPer={tiling2LabelsPer E.base.S == lp} \
        idsPer={tiling2IdsPer E.base.S == ip} buses={E.base.S.buses == buses} \
        (builder {E.base.S.buses.length}, layout {buses.length}) \
        wide={E.wideUnits.map (·.chip.name) == wide} \
        nFixed={E.base.tables.map (·.nFixed) == nFixed}"
      (← IO.getStdout).flush
  IO.println s!"(wide units, held by build: checkMixed, capacity, lookups, parts) \
    rows={E.wideUnits.map (·.rows)} keyBase={E.wideUnits.map (·.keyBase)} \
    mixedRows={Aiur.Tiling.Periodic.mixedRows E.wideUnits} \
    mixedLookups={Aiur.Tiling.Periodic.mixedLookups E.wideUnits} \
    mixedPartCount={Aiur.Tiling.Periodic.mixedPartCount E.wideUnits} bound={E.base.bound}"
  if let .ok raw := Ix.Cert.MultiStark.StarkKey.decodeRaw vk then
    let single := Ix.Cert.MultiStark.StarkKey.systemHasUnsegmentedRom raw
    let noWidths := raw.circuits.all (fun c =>
        (Ix.Cert.MultiStark.AdmissionSpec.circuitMemsegWidth? c.toAdmissionView).isNone &&
        (Ix.Cert.MultiStark.AdmissionSpec.circuitRomWidth? c.toAdmissionView).isNone) &&
      !Ix.Cert.MultiStark.AdmissionSpec.systemHasForbiddenMemseg
        (raw.circuits.map (·.toAdmissionView))
    IO.println s!"(admission) single_shard={single} no_closure_widths={noWidths}"
  let t2 ← IO.monoMsNow
  ok := (← line "bounds" (tiling2MixedBoundsB sys E.base E.wideUnits.length)
    s!"({(← IO.monoMsNow) - t2} ms)") && ok
  let t3 ← IO.monoMsNow
  ok := (← line "sem" (tiling2SemClosedB sys E) s!"({(← IO.monoMsNow) - t3} ms)") && ok
  let t4 ← IO.monoMsNow
  let shapeOk := tiling2ExportShapeB sys E
  ok := (← line "(root conjunct) shape" shapeOk s!"({(← IO.monoMsNow) - t4} ms)") && ok
  unless shapeOk do
    let specs := tiling2ExportSpecs sys E
    let bad := (List.range (max specs.length sys.circuits.size)).filterMap fun ci =>
      let s := specs.getD ci default
      let c := sys.circuits.getD ci default
      if s.rows == c.preprocessedHeight && s.width == c.preprocessedWidth then none
      else some (ci, s.rows, c.preprocessedHeight, s.width, c.preprocessedWidth)
    IO.println s!"(shape detail: circuit, spec rows, key height, spec width, key width) \
      specs={specs.length} circuits={sys.circuits.size} {bad}"
  ok := (← line "(root conjunct) pow2" (tiling2FixedPow2B sys sys.fri.logBlowup)) && ok
  ok := (← line "(root conjunct) fastOk" (Tiling2FastColumns.tiling2FastOkB E.base.S)) && ok
  match a.terminal with
  | some profile =>
    let hP := (outerProfileStrict false profile).isSome
    let hpre := (outerPreset profile).isSome
    ok := (← line "outerProfileStrict" hP s!"({profile})") && ok
    ok := (← line "outerPreset" hpre) && ok
    ok := (← line "keyCheck" (outerTiling2KeyCheckPinnedVk false true profile vk)) && ok
  | none =>
    ok := (← line "wire" (key.wireOk && key.check)) && ok
    let Pf := tiling2HopProfile key sys
    ok := (← line "profile" (tiling2PinnedProfileB Pf .ultraZk)
      "(tiling2HopProfile, .ultraZk; proved: tiling2HopProfile_profileB)") && ok
    ok := (← line "pinnedSysOk" (KeyChecks.pinnedSysOk Pf .ultraZk sys false true)) && ok
    ok := (← line "pinnedGateOk" (KeyChecks.pinnedGateOk Pf sys)
      s!"(key fri = profile fri: {decide (sys.fri = Pf.fri)})") && ok
  if a.root then
    let t5 ← IO.monoMsNow
    ok := (← line "root" (tiling2ExportRootB {} sys key.preprocessedCommit E)
      s!"({(← IO.monoMsNow) - t5} ms)") && ok
  else
    IO.println "root: not evaluated (pass --root)"
  if !ok then
    IO.println "tiling2-links: FAILED (see the lines above)"; return 1
  if !a.root then
    IO.println "tiling2-links: every evaluated line true; root not evaluated"; return 2
  IO.println "tiling2-links: all checks passed"
  return 0

end CheckTiling2Links

def main (args : List String) : IO UInt32 := do
  match CheckTiling2Links.parseArgs args {} with
  | some a@{ key := some k, pred := some p, input := some i, .. } =>
    CheckTiling2Links.run k p i a
  | _ =>
    IO.eprintln "usage: CheckTiling2Links.lean --key <vk> --pred <previous vk> \
      --input <input.json> [--layout <layout.json>] [--terminal <profile>] [--root]"
    return 2
