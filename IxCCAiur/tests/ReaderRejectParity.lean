import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify

/-! # In-Circuit Reader Reject-Parity Probe (`IxCCAiur/tests/ReaderRejectParity.lean`)

Runs the shared reject-parity fixture `Tests/Fixtures/ixon/reject-parity.txt` (shared with
`Tests/Ix/IxonRejectParity.lean` and `crates/ixon/tests/reject_parity.rs`) against the
pure first-order in-circuit readers of `IxCCAiur.IxVM`:

* `record` / `record-accept`: `IxonWire.parseWConstantExact` (wrapping
  `parseWConstantWithRefs`) and `IxonWire.parseWConstantAssumedWithRefs`.
* `noncanonical`: compared against `Ixon.Canonical.deConstant` (expected reject).
* `canonical-rule` / `canonical-rule-accept`: compared against `Ixon.Canonical.deConstant`
  (expected reject for `theorem-asserts`, accept for `theorem`).
* `tree` / `tree-accept`: `PureVerify.loadAssumptionTreeStore` keyed by the parsed Merkle
  root (computed via `PureVerify.parseATreeBodyPure` when the header byte is `0xE2`, so
  well-formed trees are tested against their structural/depth/EOF checks rather than a
  dummy root hash).
* `claim` / `claim-accept`: syntactic claim decoding via the shipped `Wire` / `ClaimVerify`
  parsers (`parseClaimHeader`, `isCheckValidator`, `parseClaimContext`, `parseAddrWords`,
  `parseOptAddrWords`, `parseRevealInfo`), plus full `IxCCAiur.IxVM.verify` on an empty
  `Store` for negative `claim` vectors.
* `env` / `env-accept` / `ixes` / `ixes-accept`: explicitly reported as `SKIP` (the
  in-circuit verifier decodes individual records, assumption trees, role tables, and claims,
  not `.ixe` environment archives or `.ixes` shard manifests).

Also includes targeted `ByteList` `≥ 256` probes exercising the `ParamsByteListOk`
precondition boundary directly on `parseWConstantExact`, `loadAssumptionTreeStore`, and
`parseClaimHeader`.

All hashing uses pure-Lean BLAKE3 (`Blake3Linear`); no `--load-dynlib` is required.

Check / run from the repository root:

```
lake -d IxCCAiur env lean -DwarningAsError=true IxCCAiur/tests/ReaderRejectParity.lean
lake -d IxCCAiur env lean --run IxCCAiur/tests/ReaderRejectParity.lean
```
-/

set_option autoImplicit false

namespace ReaderRejectParity

open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify

/-! ## Fixture Parser (matching `Tests/Ix/IxonRejectParity.lean`) -/

structure FixtureCase where
  kind : String
  name : String
  bytes : ByteArray

def hexDigit (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else none

def tokenBytes (token : String) : Except String ByteArray := do
  let (hex, count) ← match token.splitOn "*" with
    | [hex] => pure (hex, 1)
    | [hex, n] => match n.toNat? with
      | some n => pure (hex, n)
      | none => throw s!"bad repeat count in {token}"
    | _ => throw s!"bad token {token}"
  let digits := hex.toList
  unless digits.length % 2 == 0 do throw s!"odd hex token {token}"
  let mut chunk : ByteArray := .empty
  for i in [0:digits.length / 2] do
    match hexDigit digits[2 * i]!, hexDigit digits[2 * i + 1]! with
    | some hi, some lo => chunk := chunk.push (hi * 16 + lo)
    | _, _ => throw s!"bad hex token {token}"
  let mut out : ByteArray := ByteArray.emptyWithCapacity (chunk.size * count)
  for _ in [0:count] do
    out := out ++ chunk
  return out

def parseCases (text : String) : Except String (Array FixtureCase) := do
  let mut cases := #[]
  for rawLine in text.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match (line.splitOn " ").filter (!·.isEmpty) with
    | kind :: name :: tokens =>
      let mut bytes : ByteArray := .empty
      for token in tokens do
        bytes := bytes ++ (← tokenBytes token)
      cases := cases.push { kind, name, bytes }
    | _ => throw s!"bad fixture line: {line}"
  return cases

/-- Tail-recursive `ByteArray → ByteList` conversion (safe for multi-KB fixtures like `tree deep`). -/
def byteListOfByteArrayTR (ba : ByteArray) : ByteList := Id.run do
  let mut acc : ByteList := .nil
  let mut i := ba.size
  while i > 0 do
    i := i - 1
    acc := .cons ba[i]!.toNat acc
  return acc

def byteListOfNatListTR (ns : List Nat) : ByteList :=
  ns.foldr (fun b acc => .cons b acc) .nil

/-- Shift 1 unit of carry from a higher byte of the first eligible LE 32-bit word into the
immediately lower byte (`b_i + 256`, `b_{i+1}` instead of `b_i`, `b_{i+1} + 1`).
Preserves `Wire.packWordLE` while changing the `mod 256` bytes hashed by `Blake3Linear`. -/
def smuggleCarryWords : ByteList → ByteList
  | .cons b0 (.cons (b1 + 1) (.cons b2 (.cons b3 rest))) =>
    .cons (b0 + 256) (.cons b1 (.cons b2 (.cons b3 rest)))
  | .cons b0 (.cons b1 (.cons (b2 + 1) (.cons b3 rest))) =>
    .cons b0 (.cons (b1 + 256) (.cons b2 (.cons b3 rest)))
  | .cons b0 (.cons b1 (.cons b2 (.cons (b3 + 1) rest))) =>
    .cons b0 (.cons b1 (.cons (b2 + 256) (.cons b3 rest)))
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    .cons b0 (.cons b1 (.cons b2 (.cons b3 (smuggleCarryWords rest))))
  | other => other

/-! ## In-Circuit Reader Wrappers -/

def acceptsConstantExact (bs : ByteList) : Bool :=
  (parseWConstantExact bs).isSome

def acceptsConstantAssumed (bs : ByteList) : Bool :=
  (parseWConstantAssumedWithRefs bs).isSome

/-- Iterative Merkle-root computation for a `0xE2` assumption-tree body (stack-safe for deep trees
such as `tree deep`), used to key `Store.trees` when invoking `loadAssumptionTreeStore`. -/
def computeTreeRoot? (bs : ByteList) : Option DigestWords := Id.run do
  let .cons 226 body := bs | return none
  let mut cur := body
  let mut stack : List (Option DigestWords) := []
  let mut steps : Nat := 0
  let mut tmp := body
  while true do
    match tmp with
    | .nil => break
    | .cons _ r =>
      steps := steps + 1
      tmp := r
  for _ in [0:steps + 1] do
    let mut nodeHash? : Option DigestWords := none
    match cur with
    | .nil => return none
    | .cons tag rest =>
      if tag == 0 then
        let pA := parseAddrWords rest
        unless pA.ok do return none
        cur := pA.rest
        nodeHash? := some (hashLeaf33Pure pA.addr)
      else if tag == 1 then
        cur := rest
        nodeHash? := some zeroDigestWords
      else if tag == 2 then
        cur := rest
        stack := none :: stack
      else
        return none
    if let some h0 := nodeHash? then
      let mut h := h0
      let mut done := false
      while !done do
        match stack with
        | [] => return some h
        | none :: st =>
          stack := some h :: st
          done := true
        | some lh :: st =>
          h := hashNode65Pure lh h
          stack := st
  return none

def acceptsTreeStore (bs : ByteList) : Bool :=
  let root := (computeTreeRoot? bs).getD zeroDigestWords
  let s : Store :=
    { claim := .nil, consts := .empty, blobs := .empty, roles := .empty
      trees := blobTrieInsert .empty root bs, advice := .empty, hints := .empty }
  (loadAssumptionTreeStore s root).ok

/-- Syntactic in-circuit claim decoder invoking the exact shipped `Wire` / `ClaimVerify`
parsers and trailing-byte checks used by `PureVerify.verify*Store` (stopping before `Store`
lookups of referenced constants or trees). -/
def acceptsClaimSyntax (bs : ByteList) : Bool :=
  let hdr := parseClaimHeader bs
  if !hdr.ok then false
  else
    match hdr.kind with
    | .eval =>
      if hdr.validator != 3 then false
      else
        let pCtx := parseClaimContext hdr.rest
        if !pCtx.ok then false
        else
          let pIn := parseAddrWords pCtx.rest
          if !pIn.ok then false
          else
            let pOut := parseAddrWords pIn.rest
            if !pOut.ok then false
            else
              let pAsm := parseOptAddrWords pOut.rest
              pAsm.ok && pAsm.rest == .nil
    | .check | .checkEnv =>
      if !isCheckValidator hdr.validator then false
      else
        let pCtx := parseClaimContext hdr.rest
        if !pCtx.ok then false
        else
          let pTgt := parseAddrWords pCtx.rest
          if !pTgt.ok then false
          else
            let pAsm := parseOptAddrWords pTgt.rest
            if !pAsm.ok then false
            else if hdr.validator == 10 || hdr.validator == 11 then
              let pEval := parseAddrWords pAsm.rest
              pEval.ok && pEval.rest == .nil
            else
              pAsm.rest == .nil
    | .reveal =>
      if hdr.validator != 0 then false
      else
        let pComm := parseAddrWords hdr.rest
        if !pComm.ok then false
        else
          let pInfo := parseRevealInfo pComm.rest
          if !pInfo.ok then false
          else
            let pBind := parseOptAddrWords pInfo.rest
            pBind.ok && pBind.rest == .nil
    | .contains =>
      if hdr.validator != 0 then false
      else
        let pTree := parseAddrWords hdr.rest
        if !pTree.ok then false
        else
          let pTgt := parseAddrWords pTree.rest
          pTgt.ok && pTgt.rest == .nil
    | .binding =>
      if hdr.validator != 3 then false
      else
        let pSpec := parseAddrWords hdr.rest
        if !(pSpec.ok && digestWordsEq pSpec.addr specDigestWords) then false
        else
          let pBind := parseAddrWords pSpec.rest
          pBind.ok && pBind.rest == .nil
    | .retired | .unknown => false

def acceptsClaimVerifyEmpty (bs : ByteList) : Bool :=
  let d := blake3PureWords bs
  let p : VerifyParams := { claim := bs }
  verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 == 1

/-! ## Known Pre-W9 Divergences -/

structure KnownDivergence where
  caseId : String
  actual : Bool
  reason : String

/-- Explicit, audited list of known divergences between `IxCCAiur.IxVM`'s pure readers and
the canonical host readers on `reject-parity.txt` (plus `ByteList ≥ 256` precondition probes).
Populated strictly from observed mismatches; any unlisted mismatch fails the run non-zero. -/
def knownDivergences : List KnownDivergence := [
  { caseId := "noncanonical/univ-max-value [parseWConstantExact]"
    actual := true
    reason := "parseWUnivFuel ignores non-zero t.lo32 on Max (flag 1)" },
  { caseId := "noncanonical/univ-max-value [parseWConstantAssumedWithRefs]"
    actual := true
    reason := "parseWUnivFuel ignores non-zero t.lo32 on Max (flag 1)" },
  { caseId := "noncanonical/univ-imax-value [parseWConstantExact]"
    actual := true
    reason := "parseWUnivFuel ignores non-zero t.lo32 on IMax (flag 2)" },
  { caseId := "noncanonical/univ-imax-value [parseWConstantAssumedWithRefs]"
    actual := true
    reason := "parseWUnivFuel ignores non-zero t.lo32 on IMax (flag 2)" },
  { caseId := "noncanonical/univ-split-run [parseWConstantExact]"
    actual := true
    reason := "parseWUnivFuel does not reject split consecutive Succ runs (01 01 00)" },
  { caseId := "noncanonical/univ-split-run [parseWConstantAssumedWithRefs]"
    actual := true
    reason := "parseWUnivFuel does not reject split consecutive Succ runs (01 01 00)" },
  { caseId := "canonical-rule/theorem-asserts [parseWConstantExact]"
    actual := true
    reason := "parseWDef validates assertsCode range without forbidding assertions on .thm" },
  { caseId := "canonical-rule/theorem-asserts [parseWConstantAssumedWithRefs]"
    actual := true
    reason := "parseWConstantAssumedWithRefs does not forbid assertions on .thm" },
  { caseId := "tree/deep [loadAssumptionTreeStore]"
    actual := true
    reason := "loadAssumptionTreeStore passes wireParseFuel = 2^62 - 1 instead of maxDepth = 4096" },
  { caseId := "bytelist-ge256/tree-leaf-carry [loadAssumptionTreeStore]"
    actual := true
    reason := "requires ParamsByteListOk: parseAddrWords/packWordLE does not reduce bytes mod 256" },
  { caseId := "bytelist-ge256/claim-reveal-comm-256 [claimSyntax]"
    actual := true
    reason := "requires ParamsByteListOk: parseAddrWords/packWordLE does not check b < 256" }
]

def findKnown? (caseId : String) : Option KnownDivergence :=
  knownDivergences.find? (·.caseId == caseId)

/-! ## Synthetic `ByteList ≥ 256` Precondition Probes -/

structure Probe where
  caseId : String
  expected : Bool
  exec : Unit → Bool

def syntheticByteListProbes : List Probe :=
  let sampleAddr : ByteList := byteListOfNatListTR (List.range 32)
  let carriedLeaf : ByteList := smuggleCarryWords sampleAddr
  let leafTreeCarried : ByteList := .cons 226 (.cons 0 carriedLeaf)
  let revealComm256 : ByteList :=
    byteListOfNatListTR ([0xE6, 0x04, 0x00, 256] ++ List.replicate 31 0 ++ [0x00, 0x00, 0x00])
  [
    { caseId := "bytelist-ge256/const-tag-466 [parseWConstantExact]"
      expected := false
      exec := fun _ => acceptsConstantExact (byteListOfNatListTR [0xD2 + 256, 0, 0, 0, 0, 0, 1, 0, 0]) },
    { caseId := "bytelist-ge256/const-axio-unsafe-256 [parseWConstantExact]"
      expected := false
      exec := fun _ => acceptsConstantExact (byteListOfNatListTR [0xD2, 256, 0, 0, 0, 0, 1, 0, 0]) },
    { caseId := "bytelist-ge256/const-lvls-256 [parseWConstantExact]"
      expected := false
      exec := fun _ => acceptsConstantExact (byteListOfNatListTR [0xD2, 0, 256, 0, 0, 0, 1, 0, 0]) },
    { caseId := "bytelist-ge256/tree-header-482 [loadAssumptionTreeStore]"
      expected := false
      exec := fun _ => acceptsTreeStore (byteListOfNatListTR [226 + 256, 1]) },
    { caseId := "bytelist-ge256/tree-body-257 [loadAssumptionTreeStore]"
      expected := false
      exec := fun _ => acceptsTreeStore (byteListOfNatListTR [226, 257]) },
    { caseId := "bytelist-ge256/tree-leaf-carry [loadAssumptionTreeStore]"
      expected := false
      exec := fun _ =>
        let root := hashLeaf33Pure (digestWordsOfByteList sampleAddr)
        let s : Store :=
          { claim := .nil, consts := .empty, blobs := .empty, roles := .empty
            trees := blobTrieInsert .empty root leafTreeCarried, advice := .empty, hints := .empty }
        (loadAssumptionTreeStore s root).ok },
    { caseId := "bytelist-ge256/claim-header-486 [claimSyntax]"
      expected := false
      exec := fun _ =>
        acceptsClaimSyntax (byteListOfNatListTR ([0xE6 + 256, 0x04, 0x00] ++ List.replicate 32 0 ++ [0, 0, 0])) },
    { caseId := "bytelist-ge256/claim-fmt-260 [claimSyntax]"
      expected := false
      exec := fun _ =>
        acceptsClaimSyntax (byteListOfNatListTR ([0xE6, 260, 0x00] ++ List.replicate 32 0 ++ [0, 0, 0])) },
    { caseId := "bytelist-ge256/claim-reveal-comm-256 [claimSyntax]"
      expected := false
      exec := fun _ => acceptsClaimSyntax revealComm256 }
  ]

/-! ## Runner -/

def resolveFixturePath (arg? : Option String) : IO System.FilePath := do
  if let some p := arg? then
    let fp := System.FilePath.mk p
    unless ← fp.pathExists do
      throw (IO.userError s!"fixture file not found: {fp}")
    return fp
  for candidate in ["Tests/Fixtures/ixon/reject-parity.txt", "../Tests/Fixtures/ixon/reject-parity.txt"] do
    let fp := System.FilePath.mk candidate
    if ← fp.pathExists then return fp
  throw (IO.userError "could not locate Tests/Fixtures/ixon/reject-parity.txt (pass its path as argv[1])")

def boolLabel (b : Bool) : String :=
  if b then "accept" else "reject"

def probesForCase (c : FixtureCase) : Option (List Probe) :=
  let (baseKind, expected) := match c.kind.dropSuffix? "-accept" with
    | some k => (k.toString, true)
    | none => (c.kind, false)
  let bs := byteListOfByteArrayTR c.bytes
  match baseKind with
  | "record" | "noncanonical" | "canonical-rule" =>
    some [
      { caseId := s!"{c.kind}/{c.name} [parseWConstantExact]"
        expected, exec := fun _ => acceptsConstantExact bs },
      { caseId := s!"{c.kind}/{c.name} [parseWConstantAssumedWithRefs]"
        expected, exec := fun _ => acceptsConstantAssumed bs }
    ]
  | "tree" =>
    some [
      { caseId := s!"{c.kind}/{c.name} [loadAssumptionTreeStore]"
        expected, exec := fun _ => acceptsTreeStore bs }
    ]
  | "claim" =>
    let base := [
      { caseId := s!"{c.kind}/{c.name} [claimSyntax]"
        expected, exec := fun _ => acceptsClaimSyntax bs }
    ]
    if expected then some base
    else some (base ++ [
      { caseId := s!"{c.kind}/{c.name} [verify(empty)]"
        expected := false, exec := fun _ => acceptsClaimVerifyEmpty bs }
    ])
  | "env" | "ixes" => none
  | _ => some [
      { caseId := s!"{c.kind}/{c.name} [unknown-kind]"
        expected := true, exec := fun _ => false }
    ]

def run (args : List String := []) : IO UInt32 := do
  let path ← resolveFixturePath args.head?
  let text ← IO.FS.readFile path
  let cases ← IO.ofExcept (parseCases text)
  IO.println s!"# ReaderRejectParity ({path}, {cases.size} fixture rows)"
  IO.println "| case | expected | actual | status |"
  IO.println "| --- | --- | --- | --- |"
  let mut passed : Nat := 0
  let mut divergences : Nat := 0
  let mut skipped : Nat := 0
  let mut hardFails : Nat := 0
  let mut allProbes : Array Probe := #[]
  for c in cases do
    match probesForCase c with
    | none =>
      skipped := skipped + 1
      IO.println s!"| {c.kind}/{c.name} | - | - | SKIP: no in-circuit `{c.kind}` decoder |"
    | some ps =>
      for p in ps do allProbes := allProbes.push p
  for p in syntheticByteListProbes do
    allProbes := allProbes.push p
  let mut seenIds : List String := []
  for p in allProbes do
    seenIds := p.caseId :: seenIds
    let actual := p.exec ()
    let known? := findKnown? p.caseId
    let (status, isFail, isDiv) :=
      if actual == p.expected then
        match known? with
        | none => ("PASS", false, false)
        | some kd => (s!"PASS (fixed; was: {kd.reason})", false, false)
      else
        match known? with
        | some kd =>
          if actual == kd.actual then (s!"KNOWN-DIVERGENCE: {kd.reason}", false, true)
          else (s!"FAIL: unexpected divergence (known {boolLabel kd.actual}, got {boolLabel actual})", true, false)
        | none => ("FAIL: unexpected divergence", true, false)
    if isFail then hardFails := hardFails + 1
    else if isDiv then divergences := divergences + 1
    else passed := passed + 1
    IO.println s!"| {p.caseId} | {boolLabel p.expected} | {boolLabel actual} | {status} |"
  for kd in knownDivergences do
    unless seenIds.contains kd.caseId do
      hardFails := hardFails + 1
      IO.println s!"| {kd.caseId} | - | - | FAIL: stale knownDivergences entry (no matching probe) |"
  IO.println ""
  IO.println s!"Summary: {passed} pass, {divergences} known-divergence, {skipped} skip, {hardFails} fail"
  if hardFails > 0 then
    IO.eprintln s!"ReaderRejectParity: {hardFails} unexpected failure(s)"
    return 1
  return 0

end ReaderRejectParity

def main (args : List String) : IO UInt32 :=
  ReaderRejectParity.run args
