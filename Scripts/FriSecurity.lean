import Ix.Aiur.FriSecurity

/-! `lake exe fri-security`: FRI soundness estimates for a key's instance under
its own or candidate parameters. See `Ix/Aiur/FriSecurity.lean` for the bounds
and `docs/stark-parameters.md` for their use. -/

open Aiur.FriSecurity

def usage : String := "usage: fri-security [STATISTICS | -] [--instance LOG_TRACE,COLUMNS,CONSTRAINTS,MAX_DEGREE,LOOKUP_ROWS,LOOKUP_WIDTH]
    [--log-blowup N] [--queries N] [--query-pow N] [--commit-pow N] [--log-arity N]
    [--extension-degree N] [--digest-bytes N] [--hash-state-bits N] [--protocol-version N]
    [--batching tensor|powers] [--stage1-pinning]
    [--pq] [--qrom-c1 N] [--qrom-c2 N] [--max-depth-bits N] [--pq-self-test]
    [--parameters LOG_BLOWUP,QUERIES,COMMIT_POW,QUERY_POW]... [--drop I,J,...] [--set I:LOG_HEIGHT:MAIN,...]
    [--require-min-bits N] [--regime proven|proven-johnson|johnson|conjectured] [--table]

STATISTICS is the JSON of `stark-verifier statistics KEY PROOF` (an Aiur proof)
or `fri_sizing --statistics outer-vk.bin` (the compression stage's FRI key), or
- for standard input. --instance gives an instance's facts directly instead.
Each --parameters set gets its own report; the other options override the
key's parameters, which default to Aiur's when only --instance is given.
--batching overrides FRI batching (default: tensor for v6 Fp^3, powers for legacy v5).
--pq switches output to Post-Quantum QROM-Q1 (unbounded-depth) and Model-Q2 (CNS+MAXDEPTH) bounds.
--require-min-bits N exits non-zero if any evaluated parameter set falls below N
bits in the selected --regime (default: proven).
--table prints one line per parameter set with each regime's weakest term."

def natList (s : String) : Except String (List Nat) :=
  (s.splitOn ",").filter (· != "") |>.mapM fun x =>
    x.trimAscii.toString.toNat?.elim (.error s!"not a number: {x}") .ok

structure Options where
  statistics : Option String := none
  inst : Option Instance := none
  overrides : List (Parameters → Parameters) := []
  sets : Array (Nat × Nat × Nat × Nat) := #[]
  drop : List Nat := []
  shapes : List (Nat × Nat × Nat) := []
  table : Bool := false
  pq : Bool := false
  pqSelfTest : Bool := false
  requireMinBits : Option Nat := none
  regime : RegimeKind := .proven

def parse : List String → Options → Except String Options
  | [], o => .ok o
  | "--table" :: rest, o => parse rest { o with table := true }
  | "--pq" :: rest, o => parse rest { o with pq := true }
  | "--pq-self-test" :: rest, o => parse rest { o with pqSelfTest := true }
  | "--stage1-pinning" :: rest, o =>
    parse rest { o with overrides := o.overrides ++ [({ · with stage1Pinning := true })] }
  | flag :: value :: rest, o => do
    let one : Except String Nat := value.toNat?.elim (.error s!"{flag}: not a number") .ok
    match flag with
    | "--queries" => let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with queries := v })] }
    | "--query-pow" => let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with queryPow := v })] }
    | "--commit-pow" => let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with commitPow := v })] }
    | "--log-arity" => let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with logArity := v })] }
    | "--log-blowup" => let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with logBlowup := v })] }
    | "--extension-degree" =>
      let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with extensionDegree := v })] }
    | "--digest-bytes" =>
      let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with digestBytes := v })] }
    | "--hash-state-bits" =>
      let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with hashStateBits := some v })] }
    | "--qrom-c1" =>
      let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with qromC1 := Float.ofNat v })] }
    | "--qrom-c2" =>
      let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with qromC2 := Float.ofNat v })] }
    | "--max-depth-bits" =>
      let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with maxDepthBits := v })] }
    | "--protocol-version" =>
      let v ← one; parse rest { o with overrides := o.overrides ++ [({ · with protocolVersion := v })] }
    | "--batching" =>
      match Batching.parse? value with
      | some b => parse rest { o with overrides := o.overrides ++ [({ · with batching := some b })] }
      | none => .error s!"--batching must be one of: tensor, powers (got {value})"
    | "--require-min-bits" =>
      let v ← one; parse rest { o with requireMinBits := some v }
    | "--regime" =>
      match RegimeKind.parse? value with
      | some r => parse rest { o with regime := r }
      | none => .error s!"--regime must be one of: proven, proven-johnson, johnson, conjectured (got {value})"
    | "--parameters" =>
      match ← natList value with
      | [b, q, c, p] => parse rest { o with sets := o.sets.push (b, q, c, p) }
      | _ => .error "--parameters takes LOG_BLOWUP,QUERIES,COMMIT_POW,QUERY_POW"
    | "--instance" =>
      match ← natList value with
      | [lt, columns, constraints, degree, rows, width] =>
        parse rest { o with inst := some {
          logTrace := lt, columns, constraints, maxDegree := degree,
          lookupRows := rows, lookupWidth := width } }
      | _ => .error "--instance takes six numbers"
    | "--drop" => do parse rest { o with drop := ← natList value }
    | "--set" => do
      let shapes ← ((value.splitOn ",").filter (· != "")).mapM fun item => do
        match ← natList (item.replace ":" ",") with
        | [i, logHeight, main] => pure (i, logHeight, main)
        | _ => .error "--set takes I:LOG_HEIGHT:MAIN"
      parse rest { o with shapes }
    | _ =>
      if o.statistics.isNone && !flag.startsWith "--" then
        parse (value :: rest) { o with statistics := some flag }
      else .error s!"unknown option {flag}"
  | [path], o =>
    if o.statistics.isNone && !path.startsWith "--" then .ok { o with statistics := some path }
    else .error s!"unknown option {path}"

def readKey (path : String) : IO Key := do
  let text ← if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path
  IO.ofExcept <| Lean.Json.parse text >>= Key.fromJson?

def tableRow (inst : Instance) (p : Parameters) (pq : Bool := false) : String :=
  let rs := if pq then pqTerms inst p else terms inst p
  let cells := rs.map fun r =>
    let (name, bits) := r.limit
    s!"{fmt bits} ({name})"
  s!"| {p.logBlowup} | {p.queries} | {p.commitPow} | {p.queryPow} | {p.conjecturedBits} | " ++
    " | ".intercalate cells.toList ++ " |"

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" then
    IO.println usage
    let p := Parameters.default
    IO.println s!"\nAiur default: log_blowup {p.logBlowup}, {p.queries} queries, commit pow \
      {p.commitPow}, query pow {p.queryPow}: {p.conjecturedBits} conjectured query bits \
      (floor {Aiur.minConjecturedSecurityBits})"
    return if args.isEmpty then 1 else 0
  match parse args {} with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  | .ok o =>
    if o.pqSelfTest then
      match pqSelfTest with
      | .ok msg => IO.println msg; return 0
      | .error err => IO.eprintln s!"pqSelfTest FAIL: {err}"; return 1
    let key : Key ← match o.statistics, o.inst with
      | some path, none => readKey path
      | none, some _ => pure { parameters := Parameters.default, circuits := #[] }
      | _, _ => IO.eprintln "give STATISTICS or --instance, not both"; return 2
    let circuits := applyOverrides key.circuits o.drop o.shapes
    let base := o.overrides.foldl (fun p f => f p) key.parameters
    let inst := o.inst.getD (instanceOf circuits base.extensionDegree)
    let sets := if o.sets.isEmpty then #[base] else o.sets.map fun (b, q, c, pw) =>
      { base with logBlowup := b, queries := q, commitPow := c, queryPow := pw }
    if o.table then
      IO.println s!"instance: trace 2^{inst.logTrace}, {inst.columns} batched columns, \
        {inst.constraints} constraints, max degree {inst.maxDegree}, lookup rows \
        {inst.lookupRows}, lookup width {inst.lookupWidth}"
      let rs := if o.pq then pqTerms inst base else terms inst base
      let names := rs.map fun r =>
        let s := (r.name.splitOn ", m=").headD r.name
        (s.splitOn " (θ=").headD s
      IO.println s!"| log_blowup | queries | commit pow | query pow | conjectured | \
        {" | ".intercalate names.toList} |"
      for p in sets do IO.println (tableRow inst p o.pq)
    else
      let source := if o.inst.isSome then "given instance" else
        s!"{key.circuits.size} circuits ({circuits.size} after overrides)" ++
          (key.shards.map (s!", {·} shards")).getD "" ++
          (key.proofBytes.map (s!", {·} proof bytes")).getD ""
      for p in sets do IO.println (if o.pq then pqReport source inst p else report source inst p)
    if let some minBits := o.requireMinBits then
      let mut failed := false
      let modeTag := if o.pq then " PQ" else ""
      for p in sets do
        match checkMinBits inst p o.regime minBits o.pq with
        | .ok (rName, termName, bits) =>
          IO.println s!"[fri-security] PASS: ext Fp^{p.extensionDegree} digest {p.digestBytes}B \
            ({p.logBlowup},{p.queries},{p.commitPow},{p.queryPow}) \
            regime '{o.regime.label}' ({rName}) = {fmt bits} bits{modeTag} (limited by {termName}) >= {minBits}"
        | .error msg =>
          IO.eprintln s!"[fri-security] FAIL: ext Fp^{p.extensionDegree} digest {p.digestBytes}B \
            ({p.logBlowup},{p.queries},{p.commitPow},{p.queryPow}): {msg}"
          failed := true
      if failed then return 1
    return 0
