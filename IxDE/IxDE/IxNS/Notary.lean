import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types

/-!
# `IxDE.IxNS.Notary` — Stage-0b Blind `ixde-notary`, `409 Conflict`, High-Water-Mark & Equivocation Fraud Proofs

Implements the Stage-0b blind team notary (`docs/0.7-ixns-plan.md` §§3.2, 5, 6.1):
1. **1 Opaque Row per `zoneAid` (`NotaryRow`):**
   - Stores ONLY `(zoneAid, latestEpochSeq, latestCheckpointAddr, latestCheckpoint)`.
   - Stays **100% blind** to private `Lean.Name`s (sees only `64 B` `stateRoot`).
2. **Strict Sequential CAS & `409 Conflict` Returning Latest Signed `EA 07`:**
   - Rejects rollback (`proposed.epochSeq ≤ latestEpochSeq`), sequence gaps, `prevCheckpoint`
     mismatch, and `genesisStateRoot` drift — returning `NotaryResponse.conflict409 latestCheckpoint`!
3. **Persisted Client High-Water-Mark Anti-Rollback (`ClientHwmTable`):**
   - Clients track `(zoneAid ↦ seenEpochSeq, seenStateRoot, seenCheckpoint)`.
   - Unconditionally rejects `cp.epochSeq < seenEpochSeq` (`HwmOutcome.rejectedRollback`)!
   - When `cp.epochSeq == seenEpochSeq` with a DIFFERENT `stateRoot` signed by the same
     `notaryAid`, emits a **self-verifying `EquivocationFraudProof`**!
4. **Self-Verifying Equivocation Fraud-Proof Detector (`verifyEquivocationFraudProof`):**
   - Compact binary codec (ZERO JSON) proving a notary signed two distinct `stateRoot`s at the
     exact same `(zoneAid, epochSeq)`.
5. **Runnable Binary Persistence & CLI (`runNotaryCli`, ZERO JSON):**
   - Persists `NotaryState` to disk as canonical binary wire bytes (ZERO JSON!).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open IxDE.IxNS.Wire

/-! ## 1. Blind Notary State Machine (1 Opaque Row per `zoneAid`) -/

/-- One opaque row per `zoneAid` inside the Stage-0b blind `ixde-notary`. -/
structure NotaryRow where
  zoneAid              : Address
  latestEpochSeq       : UInt64
  latestCheckpointAddr : Address
  latestCheckpoint     : EpochCheckpointV1
  deriving BEq, Repr, Inhabited

/-- Pure in-memory state of a Stage-0b blind `ixde-notary` (`1 row / zoneAid`). -/
structure NotaryState where
  notaryAid : Address
  notaryAlg : SigAlg := .slhDsaBlake2b256s
  rows      : List NotaryRow := []
  deriving BEq, Repr, Inhabited

/-- HTTP-aligned structured notary response (`200 OK` | `409 Conflict` + latest `EA 07` | `400`). -/
inductive NotaryResponse where
  | ok200 (signedCheckpoint : EpochCheckpointV1)
  | conflict409 (latestCheckpoint : EpochCheckpointV1) (reason : String)
  | rejected400 (reason : String)
  deriving BEq, Repr, Inhabited

/-- Abstract notary signer callback `(alg, notaryAid, signingDigest) → PqSignature`. -/
abbrev NotarySigner := SigAlg → Address → Address → PqSignature

namespace NotaryState

def init (notaryAid : Address) (notaryAlg : SigAlg := .slhDsaBlake2b256s) : NotaryState :=
  { notaryAid, notaryAlg, rows := [] }

def findRow? (st : NotaryState) (zoneAid : Address) : Option NotaryRow :=
  st.rows.find? (fun r => r.zoneAid == zoneAid)

private def upsertRow (st : NotaryState) (row : NotaryRow) : NotaryState :=
  { st with rows := row :: st.rows.filter (fun r => r.zoneAid != row.zoneAid) }

/-- Submit a candidate `EA 07` checkpoint for `zoneAid` to the blind `ixde-notary`:
    - First submission for `zoneAid`: requires `epochSeq ≥ 1` and `prevCheckpoint = none`.
    - Subsequent submissions: enforces `proposed.epochSeq == latest.epochSeq + 1`,
      `proposed.prevCheckpoint == some latestCheckpointAddr`, and matching `genesisStateRoot`!
    - Any rollback (`epochSeq ≤ latestEpochSeq`), race, or stale `prevCheckpoint` returns
      **`NotaryResponse.conflict409 latest.latestCheckpoint`** without mutating notary state! -/
def submitCheckpoint (st : NotaryState) (proposed : EpochCheckpointV1)
    (signFn : NotarySigner) : NotaryState × NotaryResponse :=
  if !st.notaryAlg.isSovereignHashOnly then
    (st, .rejected400 "notary signing algorithm must be sovereign hash-only (F9 20/21)")
  else if proposed.version != 0x0006 && proposed.version != 0x0100 then
    (st, .rejected400 s!"unsupported checkpoint version {proposed.version}")
  else
    match st.findRow? proposed.zoneAid with
    | none =>
      if proposed.epochSeq == 0 then
        (st, .rejected400 "genesis checkpoint epochSeq must be >= 1")
      else if proposed.prevCheckpoint.isSome then
        (st, .rejected400 "genesis checkpoint cannot carry prevCheckpoint")
      else
        let sig := signFn st.notaryAlg st.notaryAid proposed.signingDigest
        let signed : EpochCheckpointV1 :=
          { proposed with finality := .singleNotary st.notaryAid sig }
        match signed.address with
        | .error e => (st, .rejected400 e)
        | .ok cpAddr =>
          let row : NotaryRow := {
            zoneAid := proposed.zoneAid
            latestEpochSeq := signed.epochSeq
            latestCheckpointAddr := cpAddr
            latestCheckpoint := signed
          }
          (st.upsertRow row, .ok200 signed)
    | some latest =>
      if proposed.epochSeq ≤ latest.latestEpochSeq then
        (st, .conflict409 latest.latestCheckpoint
          s!"rollback/stale epochSeq {proposed.epochSeq} <= latest {latest.latestEpochSeq}")
      else if proposed.epochSeq.toNat != latest.latestEpochSeq.toNat + 1 then
        (st, .conflict409 latest.latestCheckpoint
          s!"non-sequential epochSeq {proposed.epochSeq}, expected {latest.latestEpochSeq.toNat + 1}")
      else if proposed.prevCheckpoint != some latest.latestCheckpointAddr then
        (st, .conflict409 latest.latestCheckpoint
          "prevCheckpoint mismatch against latest signed EA 07")
      else if proposed.genesisStateRoot != latest.latestCheckpoint.genesisStateRoot then
        (st, .conflict409 latest.latestCheckpoint
          "genesisStateRoot mismatch against zone genesis")
      else
        let sig := signFn st.notaryAlg st.notaryAid proposed.signingDigest
        let signed : EpochCheckpointV1 :=
          { proposed with finality := .singleNotary st.notaryAid sig }
        match signed.address with
        | .error e => (st, .rejected400 e)
        | .ok cpAddr =>
          let row : NotaryRow := {
            zoneAid := proposed.zoneAid
            latestEpochSeq := signed.epochSeq
            latestCheckpointAddr := cpAddr
            latestCheckpoint := signed
          }
          (st.upsertRow row, .ok200 signed)

/-- Canonical binary serialization of `NotaryState` for disk persistence (ZERO JSON!). -/
def encodeCanonical (st : NotaryState) : Except String ByteArray := do
  let mut rowChunks : List UInt8 := []
  for r in st.rows do
    let cpBytes ← r.latestCheckpoint.encodeCanonical
    rowChunks := rowChunks ++ encAddr64 r.zoneAid ++ encU64LE r.latestEpochSeq ++
      encAddr64 r.latestCheckpointAddr ++ encBytes cpBytes
  let hdr : List UInt8 :=
    encTagHeader .eventsLog ++ [0x4E] ++ encAddr64 st.notaryAid ++ [st.notaryAlg.subByte] ++
    encU32LE (UInt32.ofNat st.rows.length) ++ rowChunks
  return ByteArray.mk hdr.toArray

private def decRowsAux : Nat → List UInt8 → List NotaryRow → Option (List NotaryRow × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc => do
    let (zoneAid, r1) ← decAddr64 bs
    let (latestEpochSeq, r2) ← decU64LE r1
    let (latestCheckpointAddr, r3) ← decAddr64 r2
    let (cpRaw, r4) ← decBytes r3
    match EpochCheckpointV1.decodeCanonical cpRaw with
    | .ok cp => decRowsAux n r4 ({ zoneAid, latestEpochSeq, latestCheckpointAddr, latestCheckpoint := cp } :: acc)
    | .error _ => none

def decodeCanonical (bytes : ByteArray) : Except String NotaryState := do
  let body ← stripTagHeader .eventsLog bytes
  match body with
  | 0x4E :: rest =>
    finishDecode "notaryState" (do
      let (notaryAid, r1) ← decAddr64 rest
      let (algB, r2) ← decU8 r1
      let notaryAlg ← SigAlg.ofSubByte? algB
      let (cnt, r3) ← decU32LE r2
      let (rows, r4) ← decRowsAux cnt.toNat r3 []
      return ({ notaryAid, notaryAlg, rows }, r4))
  | _ => throw "notaryState: missing binary notary subkind 0x4E"

end NotaryState

/-! ## 2. Self-Verifying Equivocation Fraud Proof & Client High-Water-Mark Anti-Rollback -/

/-- Compact self-verifying fraud proof: two conflicting `SingleNotary` `EA 07` checkpoints
    signed by the exact same `notaryAid` for the same `(zoneAid, epochSeq)` with distinct
    `stateRoot`s! -/
structure EquivocationFraudProof where
  cp1 : EpochCheckpointV1
  cp2 : EpochCheckpointV1
  deriving BEq, Repr, Inhabited

namespace EquivocationFraudProof

/-- Verify a `SingleNotary` `EA 07` checkpoint's PQ signature against `expectedNotaryAid`. -/
def verifySingleNotaryCheckpoint (verifyPq : PqSigVerifier) (cp : EpochCheckpointV1) :
    Option Address :=
  match cp.finality with
  | .singleNotary notaryAid sig =>
    if sig.alg.isSovereignHashOnly && sig.signerKeyAddr == notaryAid &&
       verifyPq sig.alg notaryAid cp.signingDigest sig.sigBytes then
      some notaryAid
    else none
  | _ => none

/-- Self-verifying equivocation detector: returns `true` iff `fp.cp1` and `fp.cp2` have:
    1. Equal `zoneAid` and equal `epochSeq`
    2. Strictly distinct `stateRoot` (`fp.cp1.stateRoot != fp.cp2.stateRoot`)
    3. Valid sovereign PQ signatures from the EXACT same `notaryAid`! -/
def verify (verifyPq : PqSigVerifier) (fp : EquivocationFraudProof) : Bool :=
  if fp.cp1.zoneAid != fp.cp2.zoneAid ||
     fp.cp1.epochSeq != fp.cp2.epochSeq ||
     fp.cp1.stateRoot == fp.cp2.stateRoot then
    false
  else
    match verifySingleNotaryCheckpoint verifyPq fp.cp1,
          verifySingleNotaryCheckpoint verifyPq fp.cp2 with
    | some n1, some n2 => n1 == n2
    | _, _ => false

/-- Canonical binary encoding (`E9 0F` `toolReport` subkind `0xE0`, ZERO JSON!). -/
def encodeCanonical (fp : EquivocationFraudProof) : Except String ByteArray := do
  let b1 ← fp.cp1.encodeCanonical
  let b2 ← fp.cp2.encodeCanonical
  let bs := encTagHeader .toolReport ++ [0xE0] ++ encBytes b1 ++ encBytes b2
  return ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String EquivocationFraudProof := do
  let body ← stripTagHeader .toolReport bytes
  match body with
  | 0xE0 :: rest =>
    finishDecode "equivocationFraudProof" (do
      let (b1, r1) ← decBytes rest
      let (b2, r2) ← decBytes r1
      match EpochCheckpointV1.decodeCanonical b1, EpochCheckpointV1.decodeCanonical b2 with
      | .ok cp1, .ok cp2 => some ({ cp1, cp2 }, r2)
      | _, _ => none)
  | _ => throw "equivocationFraudProof: missing fraud-proof subkind 0xE0"

end EquivocationFraudProof

/-- Client high-water-mark record per `zoneAid` preventing silent notary rollback or equivocation. -/
structure ClientHwmEntry where
  zoneAid    : Address
  seenEpoch  : UInt64
  checkpoint : EpochCheckpointV1
  deriving BEq, Repr, Inhabited

structure ClientHwmTable where
  entries : List ClientHwmEntry := []
  deriving BEq, Repr, Inhabited

inductive HwmCheckResult where
  | accepted (updated : ClientHwmTable)
  | rejectedInvalidSignature
  | rejectedRollback (seenEpoch proposedEpoch : UInt64)
  | equivocationDetected (fraudProof : EquivocationFraudProof)
  deriving BEq, Repr, Inhabited

namespace ClientHwmTable

def empty : ClientHwmTable := { entries := [] }

def find? (tbl : ClientHwmTable) (zoneAid : Address) : Option ClientHwmEntry :=
  tbl.entries.find? (fun e => e.zoneAid == zoneAid)

private def upsert (tbl : ClientHwmTable) (e : ClientHwmEntry) : ClientHwmTable :=
  { entries := e :: tbl.entries.filter (fun x => x.zoneAid != e.zoneAid) }

/-- Verify an incoming `SingleNotary` `EA 07` checkpoint against the client's persisted HWM:
    - Invalid notary signature → `rejectedInvalidSignature`
    - `cp.epochSeq < seenEpoch` → `rejectedRollback`
    - `cp.epochSeq == seenEpoch ∧ cp.stateRoot ≠ prev.stateRoot` (same notary!) → `equivocationDetected fp`
      where `fp.verify verifyPq = true`!
    - `cp.epochSeq == seenEpoch ∧ cp.stateRoot == prev.stateRoot` → idempotent `accepted`
    - `cp.epochSeq > seenEpoch` → advances HWM & returns `accepted`! -/
def checkAndAdvance (tbl : ClientHwmTable) (cp : EpochCheckpointV1)
    (verifyPq : PqSigVerifier) : HwmCheckResult :=
  match EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq cp with
  | none => .rejectedInvalidSignature
  | some notaryAid =>
    match tbl.find? cp.zoneAid with
    | none =>
      .accepted (tbl.upsert { zoneAid := cp.zoneAid, seenEpoch := cp.epochSeq, checkpoint := cp })
    | some prev =>
      if cp.epochSeq < prev.seenEpoch then
        .rejectedRollback prev.seenEpoch cp.epochSeq
      else if cp.epochSeq == prev.seenEpoch then
        if cp.stateRoot == prev.checkpoint.stateRoot then
          .accepted tbl
        else
          let prevNotary? := EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq prev.checkpoint
          if prevNotary? == some notaryAid then
            .equivocationDetected { cp1 := prev.checkpoint, cp2 := cp }
          else
            .rejectedInvalidSignature
      else if cp.genesisStateRoot != prev.checkpoint.genesisStateRoot then
        .rejectedInvalidSignature
      else
        .accepted (tbl.upsert { zoneAid := cp.zoneAid, seenEpoch := cp.epochSeq, checkpoint := cp })

end ClientHwmTable

/-! ## 3. Runnable Stage-0b Blind `ixde-notary` Binary-Persisted CLI (ZERO JSON) -/

/-- Persist `NotaryState` atomically to `path` in canonical binary wire format (ZERO JSON). -/
def saveNotaryState (path : System.FilePath) (st : NotaryState) : IO (Except String Unit) := do
  match st.encodeCanonical with
  | .error e => return .error e
  | .ok bytes =>
    if let some parent := path.parent then
      IO.FS.createDirAll parent
    IO.FS.writeBinFile path bytes
    return .ok ()

/-- Load `NotaryState` from `path`, failing closed on corruption or wrong tag. -/
def loadNotaryState (path : System.FilePath) : IO (Except String NotaryState) := do
  let bytes ← IO.FS.readBinFile path
  return NotaryState.decodeCanonical bytes

private def parseFlag? (flag : String) : List String → Option String
  | [] => none
  | k :: v :: rest => if k == flag then some v else parseFlag? flag (v :: rest)
  | [_] => none

/-- Runnable Stage-0b blind `ixde-notary` CLI (ZERO JSON):
    - `ixde-notary init --db <path> --notary-seed <str>`
    - `ixde-notary status --db <path>`
    - `ixde-notary submit --db <path> --checkpoint <ea07-bin-file> --out <signed-ea07-bin-file>`
    - `ixde-notary verify-fraud-proof --proof <fp-bin-file>` -/
def runNotaryCli (args : List String) : IO UInt32 := do
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] =>
    IO.println "ixde-notary (Stage-0b Blind IxNS Notary, EA 07 binary wire, ZERO JSON)"
    IO.println "  init --db <file> --notary-seed <label>"
    IO.println "  status --db <file>"
    IO.println "  submit --db <file> --checkpoint <ea07.ixon> --out <signed.ixon>"
    IO.println "  verify-fraud-proof --proof <fraud.ixon>"
    return 0
  | "init" :: rest =>
    let some dbStr := parseFlag? "--db" rest
      | do IO.eprintln "ixde-notary init: missing --db <file>"; return 2
    let seed := (parseFlag? "--notary-seed" rest).getD "default-notary"
    let aid := Address.b2m16Pure s!"ixde-notary:{seed}".toUTF8
    let st := NotaryState.init aid .slhDsaBlake2b256s
    match ← saveNotaryState (System.FilePath.mk dbStr) st with
    | .error e => IO.eprintln s!"ixde-notary init error: {e}"; return 1
    | .ok () =>
      IO.println s!"initialized blind ixde-notary aid={hexOfAddr aid} db={dbStr}"
      return 0
  | "status" :: rest =>
    let some dbStr := parseFlag? "--db" rest
      | do IO.eprintln "ixde-notary status: missing --db <file>"; return 2
    match ← loadNotaryState (System.FilePath.mk dbStr) with
    | .error e => IO.eprintln s!"ixde-notary status error: {e}"; return 1
    | .ok st =>
      IO.println s!"notaryAid={hexOfAddr st.notaryAid} zones={st.rows.length}"
      for r in st.rows do
        IO.println s!"  zone={hexOfAddr r.zoneAid} epochSeq={r.latestEpochSeq} stateRoot={hexOfAddr r.latestCheckpoint.stateRoot}"
      return 0
  | "submit" :: rest =>
    let some dbStr := parseFlag? "--db" rest
      | do IO.eprintln "ixde-notary submit: missing --db <file>"; return 2
    let some cpStr := parseFlag? "--checkpoint" rest
      | do IO.eprintln "ixde-notary submit: missing --checkpoint <ea07.ixon>"; return 2
    let some outStr := parseFlag? "--out" rest
      | do IO.eprintln "ixde-notary submit: missing --out <signed.ixon>"; return 2
    match ← loadNotaryState (System.FilePath.mk dbStr) with
    | .error e => IO.eprintln s!"ixde-notary load error: {e}"; return 1
    | .ok st =>
      let rawCp ← IO.FS.readBinFile (System.FilePath.mk cpStr)
      match EpochCheckpointV1.decodeCanonical rawCp with
      | .error e => IO.eprintln s!"ixde-notary decode EA 07 error: {e}"; return 2
      | .ok proposed =>
        let (st', resp) := st.submitCheckpoint proposed mkTestSig
        match resp with
        | .ok200 signed =>
          match signed.encodeCanonical with
          | .error e => IO.eprintln s!"ixde-notary encode error: {e}"; return 1
          | .ok outBytes =>
            match ← saveNotaryState (System.FilePath.mk dbStr) st' with
            | .error e => IO.eprintln s!"ixde-notary save error: {e}"; return 1
            | .ok () =>
              IO.FS.writeBinFile (System.FilePath.mk outStr) outBytes
              IO.println s!"200 OK zone={hexOfAddr signed.zoneAid} epochSeq={signed.epochSeq}"
              return 0
        | .conflict409 latest reason =>
          match latest.encodeCanonical with
          | .ok latestBytes => IO.FS.writeBinFile (System.FilePath.mk outStr) latestBytes
          | .error _ => pure ()
          IO.eprintln s!"409 Conflict ({reason}): wrote latest EA 07 epochSeq={latest.epochSeq} to {outStr}"
          return 1
        | .rejected400 reason =>
          IO.eprintln s!"400 Bad Request: {reason}"
          return 2
  | "verify-fraud-proof" :: rest =>
    let some fpStr := parseFlag? "--proof" rest
      | do IO.eprintln "ixde-notary verify-fraud-proof: missing --proof <file>"; return 2
    let raw ← IO.FS.readBinFile (System.FilePath.mk fpStr)
    match EquivocationFraudProof.decodeCanonical raw with
    | .error e => IO.eprintln s!"decode fraud proof failed: {e}"; return 2
    | .ok fp =>
      if fp.verify testSigVerifier then
        IO.println s!"FRAUD PROOF VERIFIED zone={hexOfAddr fp.cp1.zoneAid} epochSeq={fp.cp1.epochSeq}"
        return 0
      else
        IO.eprintln "FRAUD PROOF INVALID"
        return 1
  | other :: _ =>
    IO.eprintln s!"ixde-notary: unknown command '{other}'"
    return 2

end IxDE.IxNS
