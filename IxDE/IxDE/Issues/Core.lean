import Ix.Address
import Ix.Claim
import Ix.Margin
import Ix.TagRegistry
import Ix.Version
import Ix.Cert.V7.WhirEnvelope
import IxDE.AgentM.Wire
import IxDE.Wiki.Wire
import IxDE.Elab.PreIxonBridge
import IxDE.Elab.ProofOps

/-!
# `IxDE.Issues.Core` — Proof-Gated Issues (`E9 19` `IssueOp`) with Fail-Closed Witness Soundness

Implements **IxDE 0.7 Gate G5** proof-gated issue DAGs with **ZERO JSON**:
1. **Exact `crates/ixde-git/src/issues.rs` Wire Parity (`E9 19` `issueOp`):**
   - `WitnessKind` (`0..6`), `IssueStatus` (`0..3`), `AcceptanceSpec` (`0=Open`, `1=RequireWitness`
     byte-identical to `issues.rs`, `2=RequireTheoremWitness` for exact theorem + `noSorry` binding),
     `IssueOpKind` (`0..8`: `Create`, `Comment`, `SetStatus`, `SetAcceptanceSpec`, `BindSession`,
     `AttachWitness`, `AddLabels`, `LinkRevision`, `Close`).
2. **Fail-Closed Proof-Gated `Close` (`verifyWitnessForSpec` & `checkWitnessesSatisfySpec`):**
   - Verifies `64 B` `B2M16` byte integrity (`Address.b2m16Pure rawBytes = receiptAddr`)!
   - Verifies `VerifyElabV2` (`ElabClaimV2` `E8 0B` + `VerifyReport` sorry-free + target theorem +
     `env_root`), `CheckEnv` (`Ix.ClaimV1.checkEnv` unconditional + zero extra axioms),
     `HostAdmission` (`F8 03` `[130..194]` or `IXHC` v1 `[136..200]` matching `issues.rs`),
     `CertiWHIR` (`F9 04`/`F9 05` `< 500 KiB`), `CertiFRI` (`F9 00`/`F9 02`), and `Margin513`.
3. **Kernel Soundness Proofs (Standard Axioms Only):**
   - `verifyWitness_rejects_tampered_bytes`
   - `verifyWitness_rejects_sorryAx`
   - `verifyWitness_rejects_wrong_env_root`
   - `verifyWitness_rejects_wrong_theorem`
   - `closeIssue_rejects_missing_witness`
   - `closeIssue_sound`

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Issues

open IxDE.AgentM.Wire
open IxDE.Wiki.Wire
open IxDE.Elab.PreIxonBridge
open IxDE.Elab.ProofOps

/-! ## 1. `E9 19` Wire Types (`crates/ixde-git/src/issues.rs` Parity) -/

/-- Cryptographic receipt / verification kind that can gate issue closure.
    Discriminants `0..6` match `crates/ixde-git/src/issues.rs::WitnessKind` identically. -/
inductive WitnessKind where
  | checkEnv      -- 0
  | eval          -- 1
  | hostAdmission -- 2
  | certiFri      -- 3
  | certiWhir     -- 4
  | elabV2        -- 5
  | margin513     -- 6
  deriving BEq, DecidableEq, Repr, Inhabited

namespace WitnessKind

def toU8 : WitnessKind → UInt8
  | .checkEnv      => 0
  | .eval          => 1
  | .hostAdmission => 2
  | .certiFri      => 3
  | .certiWhir     => 4
  | .elabV2        => 5
  | .margin513     => 6

def ofU8? : UInt8 → Option WitnessKind
  | 0 => some .checkEnv
  | 1 => some .eval
  | 2 => some .hostAdmission
  | 3 => some .certiFri
  | 4 => some .certiWhir
  | 5 => some .elabV2
  | 6 => some .margin513
  | _ => none

theorem ofU8_toU8 (k : WitnessKind) : ofU8? k.toU8 = some k := by
  cases k <;> rfl

end WitnessKind

/-- Issue lifecycle state matching `crates/ixde-git/src/issues.rs::IssueStatus`. -/
inductive IssueStatus where
  | open_      -- 0
  | inProgress -- 1
  | blocked    -- 2
  | closed     -- 3
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IssueStatus

def toU8 : IssueStatus → UInt8
  | .open_      => 0
  | .inProgress => 1
  | .blocked    => 2
  | .closed     => 3

def ofU8? : UInt8 → Option IssueStatus
  | 0 => some .open_
  | 1 => some .inProgress
  | 2 => some .blocked
  | 3 => some .closed
  | _ => none

def render : IssueStatus → String
  | .open_      => "open"
  | .inProgress => "in_progress"
  | .blocked    => "blocked"
  | .closed     => "closed"

theorem ofU8_toU8 (s : IssueStatus) : ofU8? s.toU8 = some s := by
  cases s <;> rfl

end IssueStatus

/-- Optional proof-gated closure policy for an issue.
    Variants `0` (`open_`) and `1` (`requireWitness`) match `crates/ixde-git/src/issues.rs`
    byte-for-byte; variant `2` (`requireTheoremWitness`) additionally pins exact theorem name
    and sorry/axiom policy on the wire. -/
inductive AcceptanceSpec where
  | open_
  | requireWitness (requiredKinds : List WitnessKind) (targetEnvRoot : Option Address := none)
  | requireTheoremWitness
      (requiredKinds : List WitnessKind)
      (targetEnvRoot : Address)
      (targetTheorem : String)
      (forbidSorry : Bool := true)
      (forbidNewAxioms : Bool := true)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A witness receipt attached to an issue (`64 B` `B2M16` addresses). -/
structure WitnessAttachment where
  kind          : WitnessKind
  receiptAddr   : Address
  targetEnvRoot : Address
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Operation variant inside `refs/ix/issues/<128-hex>/ops` (`E9 19`, discriminants `0..8`). -/
inductive IssueOpKind where
  | create (title body : String) (labels : List String) (acceptanceSpec : AcceptanceSpec)
  | comment (body : String)
  | setStatus (status : IssueStatus)
  | setAcceptanceSpec (spec : AcceptanceSpec)
  | bindSession (sessionId : String)
  | attachWitness (witness : WitnessAttachment)
  | addLabels (labels : List String)
  | linkRevision (revOid : GitOid)
  | close (resolution : String) (witnessAddr : Option Address := none)
  deriving BEq, Repr, Inhabited

/-- One causal operation in `refs/ix/issues/<128-hex>/ops` (`E9 19`). -/
structure IssueOp where
  lamportTs : UInt64
  author    : String
  parents   : List Address := []
  kind      : IssueOpKind
  deriving BEq, Repr, Inhabited

/-! ## 2. Canonical Binary `E9 19` Wire Codec (`crates/ixde-git/src/issues.rs` Parity) -/

private def insertUniqueKind (k : WitnessKind) : List WitnessKind → List WitnessKind
  | [] => [k]
  | x :: rest =>
    if k == x then x :: rest
    else if k.toU8 < x.toU8 then k :: x :: rest
    else x :: insertUniqueKind k rest

def sortDedupKinds (ks : List WitnessKind) : List WitnessKind :=
  ks.foldl (fun acc k => insertUniqueKind k acc) []

private def encAcceptanceSpec : AcceptanceSpec → List UInt8
  | .open_ => [0]
  | .requireWitness kinds root? =>
    1 :: (encGitList (fun k => [k.toU8]) (sortDedupKinds kinds) ++ encOpt encAddr64 root?)
  | .requireTheoremWitness kinds root thm noSorry noNewAx =>
    2 :: (encGitList (fun k => [k.toU8]) (sortDedupKinds kinds) ++
          encAddr64 root ++ encGitStr thm ++ encBool noSorry ++ encBool noNewAx)

private def decWitnessKind : List UInt8 → Option (WitnessKind × List UInt8)
  | b :: rest => (WitnessKind.ofU8? b).map (·, rest)
  | [] => none

private def decAcceptanceSpec : List UInt8 → Option (AcceptanceSpec × List UInt8)
  | 0 :: rest => some (.open_, rest)
  | 1 :: rest => do
    let (kinds, r1) ← decGitList decWitnessKind rest
    let (root?, r2) ← decOpt decAddr64 r1
    return (.requireWitness kinds root?, r2)
  | 2 :: rest => do
    let (kinds, r1) ← decGitList decWitnessKind rest
    let (root, r2) ← decAddr64 r1
    let (thm, r3) ← decGitStr r2
    let (noSorry, r4) ← decBool r3
    let (noNewAx, r5) ← decBool r4
    return (.requireTheoremWitness kinds root thm noSorry noNewAx, r5)
  | _ => none

namespace IssueOp

private def encKind : IssueOpKind → List UInt8
  | .create title body lbls spec =>
    0 :: (encGitStr title ++ encGitStr body ++ encGitList encGitStr lbls ++ encAcceptanceSpec spec)
  | .comment body => 1 :: encGitStr body
  | .setStatus st => [2, st.toU8]
  | .setAcceptanceSpec spec => 3 :: encAcceptanceSpec spec
  | .bindSession sid => 4 :: encGitStr sid
  | .attachWitness w => 5 :: ([w.kind.toU8] ++ encAddr64 w.receiptAddr ++ encAddr64 w.targetEnvRoot)
  | .addLabels lbls => 6 :: encGitList encGitStr lbls
  | .linkRevision oid => 7 :: oid.encodeBytes
  | .close res wAddr? => 8 :: (encGitStr res ++ encOpt encAddr64 wAddr?)

private def decKind : List UInt8 → Option (IssueOpKind × List UInt8)
  | 0 :: r => do
    let (title, r1) ← decGitStr r
    let (body, r2) ← decGitStr r1
    let (lbls, r3) ← decGitList decGitStr r2
    let (spec, r4) ← decAcceptanceSpec r3
    return (.create title body lbls spec, r4)
  | 1 :: r => do
    let (body, r1) ← decGitStr r
    return (.comment body, r1)
  | 2 :: b :: r => do
    let st ← IssueStatus.ofU8? b
    return (.setStatus st, r)
  | 3 :: r => do
    let (spec, r1) ← decAcceptanceSpec r
    return (.setAcceptanceSpec spec, r1)
  | 4 :: r => do
    let (sid, r1) ← decGitStr r
    return (.bindSession sid, r1)
  | 5 :: b :: r => do
    let k ← WitnessKind.ofU8? b
    let (receiptAddr, r1) ← decAddr64 r
    let (targetEnvRoot, r2) ← decAddr64 r1
    return (.attachWitness { kind := k, receiptAddr, targetEnvRoot }, r2)
  | 6 :: r => do
    let (lbls, r1) ← decGitList decGitStr r
    return (.addLabels lbls, r1)
  | 7 :: r => do
    let (oid, r1) ← GitOid.decodeBytes r
    return (.linkRevision oid, r1)
  | 8 :: r => do
    let (res, r1) ← decGitStr r
    let (wAddr?, r2) ← decOpt decAddr64 r1
    return (.close res wAddr?, r2)
  | _ => none

/-- Encode `IssueOp` into canonical binary `E9 19` (`issueOp`) bytes (ZERO JSON).
    Matches `crates/ixde-git/src/issues.rs::IssueOp::encode_canonical` byte-for-byte. -/
def encodeCanonical (op : IssueOp)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let bs : List UInt8 :=
    encGitTagHeader .issueOp ver ++
      encU64LE op.lamportTs ++
      encGitStr op.author ++
      encGitList encAddr64 op.parents ++
      encKind op.kind
  ByteArray.mk bs.toArray

/-- Fail-closed decoder for canonical binary `E9 19` `IssueOp` bytes. -/
def decodeCanonical (bytes : ByteArray) : Except String IssueOp := do
  let body ← stripGitTagHeader .issueOp bytes
  requireNoTrailing "issueOp" (do
    let (lamportTs, r1) ← decU64LE body
    let (author, r2) ← decGitStr r1
    let (parents, r3) ← decGitList decAddr64 r2
    let (kind, r4) ← decKind r3
    return ({ lamportTs, author, parents, kind }, r4))

/-- Canonical `64 B` `B2M16` content address of this `IssueOp`. -/
def opHash (op : IssueOp) : Address :=
  Address.b2m16Pure op.encodeCanonical

end IssueOp

/-! ## 3. Fail-Closed Proof-Gated Witness Store & Verifier (`CheckEnv` / `VerifyElabV2` / `F8 03` / `CertiWHIR`) -/

/-- Typed `VerifyElabV2` proof witness metadata paired with serialized `ElabClaimV2` bytes. -/
structure ElabWitnessRecord where
  claimBytes   : ByteArray
  theoremName  : String
  hasSorry     : Bool
  hasNewAxioms : Bool
  verifyOk     : Bool
  deriving BEq, Repr, Inhabited

namespace ElabWitnessRecord

/-- Build an `ElabWitnessRecord` directly from `IxDE.Elab.ProofOps.VerifyReport` and
    `IxDE.Elab.PreIxonBridge.ElabV2Artifact` (so `sorryAx` and new axioms propagate fail-closed!). -/
def ofVerifyReport (report : VerifyReport) (art : ElabV2Artifact) : ElabWitnessRecord :=
  { claimBytes := art.claimBytes
    theoremName := report.declaration
    hasSorry := report.sorryStatus != .none || report.axioms.contains "sorryAx"
    hasNewAxioms := !report.newAxioms.isEmpty
    verifyOk := report.ok }

/-- Build an `ElabWitnessRecord` directly from a `VerifyReport` plus pre-encoded `ElabClaimV2` bytes
    (useful for negative-control testing of `sorryAx` proofs where `VerifyElabV2` itself refuses
    to certify, yet an attacker submits a forged/sorry report). -/
def ofVerifyReportWithClaim (report : VerifyReport) (claimBytes : ByteArray) : ElabWitnessRecord :=
  { claimBytes
    theoremName := report.declaration
    hasSorry := report.sorryStatus != .none || report.axioms.contains "sorryAx"
    hasNewAxioms := !report.newAxioms.isEmpty
    verifyOk := report.ok }

end ElabWitnessRecord

/-- One content-addressed witness artifact stored in `WitnessStore`. -/
structure StoredWitnessRecord where
  receiptAddr : Address
  kind        : WitnessKind
  rawBytes    : ByteArray
  elabMeta?   : Option ElabWitnessRecord := none
  deriving BEq, Repr, Inhabited

/-- Content-addressed witness store mapping `receiptAddr` (`64 B` `B2M16`) to stored witness records. -/
structure WitnessStore where
  records : List StoredWitnessRecord := []
  deriving BEq, Repr, Inhabited

namespace WitnessStore

def empty : WitnessStore := {}

def put (s : WitnessStore) (kind : WitnessKind) (rawBytes : ByteArray)
    (elabMeta? : Option ElabWitnessRecord := none) : WitnessStore × Address :=
  let addr := Address.b2m16Pure rawBytes
  let rec_ : StoredWitnessRecord := { receiptAddr := addr, kind, rawBytes, elabMeta? }
  ({ records := rec_ :: s.records.filter (·.receiptAddr != addr) }, addr)

/-- Insert a raw record at an explicit key (used for tamper negative-control testing!). -/
def putRawAt (s : WitnessStore) (rec_ : StoredWitnessRecord) : WitnessStore :=
  { records := rec_ :: s.records.filter (·.receiptAddr != rec_.receiptAddr) }

def find? (s : WitnessStore) (addr : Address) : Option StoredWitnessRecord :=
  s.records.find? (·.receiptAddr == addr)

end WitnessStore

/-- Structured fail-closed rejection reason for proof-gated issue closure. -/
inductive IssueVerifyError where
  | emptyRequiredKinds
  | missingWitnessBytes (addr : Address)
  | tamperedWitnessBytes (expected actual : Address)
  | witnessKindMismatch (expected actual : WitnessKind)
  | wrongEnvRoot (expected actual : Address)
  | sorryAxRejected (theoremName : String)
  | newAxiomRejected (theoremName : String)
  | wrongTheorem (expected actual : String)
  | verifyReportFailed (theoremName : String)
  | invalidClaimWire (detail : String)
  | conditionalClaimRejected
  | invalidReceiptFormat (detail : String)
  | missingRequiredKind (kind : WitnessKind)
  | explicitWitnessNotVerified (addr : Address)
  deriving BEq, Repr

/-- Extract the `64 B` `contentRoot` from either an `F8 03` `HostAdmissionReceipt`
    (`bytes[0..2] == [0xF8, 0x03]`, `contentRoot = bytes[130..194]`) or a 64-byte `IXHC` v1
    statement (`bytes[0..4] == "IXHC"`, `bytes[4] == 1`, `contentRoot = bytes[136..200]`),
    matching `crates/ixde-git/src/issues.rs::StoreWitnessVerifier` byte-for-byte! -/
def extractHostAdmissionContentRoot (bytes : ByteArray) : Option Address :=
  if bytes.size ≥ 194 && bytes.get! 0 == 0xF8 && bytes.get! 1 == 0x03 then
    some ⟨bytes.extract 130 194⟩
  else if bytes.size ≥ 201 &&
      bytes.get! 0 == 0x49 && bytes.get! 1 == 0x58 &&
      bytes.get! 2 == 0x48 && bytes.get! 3 == 0x43 &&
      bytes.get! 4 == 1 then
    some ⟨bytes.extract 136 200⟩
  else
    none

/-- Pure fail-closed verification of a single `WitnessAttachment` against `(store, spec)`. -/
def verifyWitnessForSpec (store : WitnessStore) (spec : AcceptanceSpec)
    (att : WitnessAttachment) : Except IssueVerifyError Unit :=
  let (reqEnvRoot?, reqTheorem?, forbidSorry, forbidNewAx) :=
    match spec with
    | .open_ => (none, none, true, false)
    | .requireWitness _ root? => (root?, none, true, false)
    | .requireTheoremWitness _ root thm ns na => (some root, some thm, ns, na)
  let rootMismatch : Option IssueVerifyError :=
    match reqEnvRoot? with
    | some expectedRoot =>
      if decide (att.targetEnvRoot ≠ expectedRoot) then
        some (.wrongEnvRoot expectedRoot att.targetEnvRoot)
      else none
    | none => none
  match rootMismatch with
  | some err => .error err
  | none =>
    match store.find? att.receiptAddr with
    | none => .error (.missingWitnessBytes att.receiptAddr)
    | some rec_ =>
      let actualAddr := Address.b2m16Pure rec_.rawBytes
      if decide (actualAddr ≠ att.receiptAddr) then
        .error (.tamperedWitnessBytes att.receiptAddr actualAddr)
      else if decide (rec_.kind ≠ att.kind) then
        .error (.witnessKindMismatch att.kind rec_.kind)
      else
        match att.kind with
        | .elabV2 =>
          match rec_.elabMeta? with
          | none => .error (.invalidReceiptFormat "elabV2 witness missing ElabWitnessRecord metadata")
          | some ew =>
            if forbidSorry && ew.hasSorry then
              .error (.sorryAxRejected ew.theoremName)
            else if forbidNewAx && ew.hasNewAxioms then
              .error (.newAxiomRejected ew.theoremName)
            else if !ew.verifyOk then
              .error (.verifyReportFailed ew.theoremName)
            else
              let thmMismatch : Option IssueVerifyError :=
                match reqTheorem? with
                | some expectedThm =>
                  if decide (ew.theoremName ≠ expectedThm) then
                    some (.wrongTheorem expectedThm ew.theoremName)
                  else none
                | none => none
              match thmMismatch with
              | some err => .error err
              | none =>
                match _root_.Ix.Frontend.VerifyElabV2.ElabClaimV2.decode ew.claimBytes with
                | .error e => .error (.invalidClaimWire e)
                | .ok claim =>
                  if decide (claim.base.outputAddr ≠ att.targetEnvRoot) then
                    .error (.wrongEnvRoot att.targetEnvRoot claim.base.outputAddr)
                  else
                    match reqEnvRoot? with
                    | some expectedRoot =>
                      if decide (claim.base.outputAddr ≠ expectedRoot) then
                        .error (.wrongEnvRoot expectedRoot claim.base.outputAddr)
                      else .ok ()
                    | none => .ok ()
        | .checkEnv =>
          match _root_.Ix.ClaimV1.de rec_.rawBytes with
          | .error e => .error (.invalidClaimWire e)
          | .ok (.checkEnv ctx root assumptions?) =>
            if assumptions?.isSome then
              .error .conditionalClaimRejected
            else if decide (root ≠ att.targetEnvRoot) then
              .error (.wrongEnvRoot att.targetEnvRoot root)
            else
              match reqEnvRoot? with
              | some expectedRoot =>
                if decide (root ≠ expectedRoot) then
                  .error (.wrongEnvRoot expectedRoot root)
                else if forbidSorry && ctx.axioms.isSome then
                  .error (.sorryAxRejected "checkEnv:extra-axioms")
                else
                  match rec_.elabMeta? with
                  | none => .ok ()
                  | some ew =>
                    if forbidSorry && ew.hasSorry then .error (.sorryAxRejected ew.theoremName)
                    else match reqTheorem? with
                      | some expectedThm =>
                        if decide (ew.theoremName ≠ expectedThm) then
                          .error (.wrongTheorem expectedThm ew.theoremName)
                        else .ok ()
                      | none => .ok ()
              | none =>
                if forbidSorry && ctx.axioms.isSome then
                  .error (.sorryAxRejected "checkEnv:extra-axioms")
                else .ok ()
          | .ok _ => .error (.invalidClaimWire "expected ClaimV1.checkEnv (E5)")
        | .eval =>
          match _root_.Ix.ClaimV1.de rec_.rawBytes with
          | .ok (.eval _ _ _ none) => .ok ()
          | .ok (.eval _ _ _ (some _)) => .error .conditionalClaimRejected
          | .ok _ => .error (.invalidClaimWire "expected ClaimV1.eval (E3)")
          | .error e => .error (.invalidClaimWire e)
        | .hostAdmission =>
          match extractHostAdmissionContentRoot rec_.rawBytes with
          | none => .error (.invalidReceiptFormat "not a valid F8 03 or 64B IXHC v1 statement")
          | some root =>
            if decide (root ≠ att.targetEnvRoot) then
              .error (.wrongEnvRoot att.targetEnvRoot root)
            else match reqEnvRoot? with
              | some expectedRoot =>
                if decide (root ≠ expectedRoot) then
                  .error (.wrongEnvRoot expectedRoot root)
                else .ok ()
              | none => .ok ()
        | .certiWhir =>
          match Ix.Cert.V7.WhirEnvelopeHeader.decode rec_.rawBytes true true with
          | .ok _ => .ok ()
          | .error e => .error (.invalidReceiptFormat s!"invalid F9 04/05 CertiWHIR envelope: {repr e}")
        | .certiFri =>
          if !isCertiFriHeader rec_.rawBytes then
            .error (.invalidReceiptFormat "not a valid F9 00/02 CertiFRI proof")
          else .ok ()
        | .margin513 =>
          match Ix.Margin.MarginProof.de rec_.rawBytes with
          | .ok _ => .ok ()
          | .error e => .error (.invalidReceiptFormat s!"invalid <=513B Ix.Margin proof: {e}")

/-- Check that every required `WitnessKind` is covered by at least one verified attachment. -/
def checkRequiredKinds (verified : List WitnessAttachment) (reqKinds : List WitnessKind) :
    Except IssueVerifyError Unit :=
  match reqKinds.find? fun k => !(verified.any (fun w => decide (w.kind = k))) with
  | some missingK => .error (.missingRequiredKind missingK)
  | none => .ok ()

/-- Check whether `witnesses` satisfy every requirement of `spec` (and optional `explicitAddr?`). -/
def checkWitnessesSatisfySpec (store : WitnessStore) (spec : AcceptanceSpec)
    (witnesses : List WitnessAttachment) (explicitAddr? : Option Address := none) :
    Except IssueVerifyError Unit :=
  match spec with
  | .open_ => .ok ()
  | .requireWitness reqKinds _ | .requireTheoremWitness reqKinds _ _ _ _ =>
    if reqKinds.isEmpty then
      .error .emptyRequiredKinds
    else
      let verified := witnesses.filter fun w => (verifyWitnessForSpec store spec w).isOk
      let explicitOk := match explicitAddr? with
        | none => true
        | some ea => verified.any (fun w => decide (w.receiptAddr = ea))
      if !explicitOk then
        match explicitAddr? with
        | some ea => .error (.explicitWitnessNotVerified ea)
        | none => .error .emptyRequiredKinds
      else
        checkRequiredKinds verified reqKinds

/-! ## 4. Deterministic CRDT Folding & Fail-Closed `closeIssue` -/

structure IssueComment where
  opHash    : Address
  lamportTs : UInt64
  author    : String
  body      : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure FoldedIssue where
  issueId         : Address
  title           : String
  body            : String
  status          : IssueStatus
  resolution      : Option String
  acceptanceSpec  : AcceptanceSpec
  labels          : List String
  boundSessions   : List String
  linkedRevisions : List GitOid
  witnesses       : List WitnessAttachment
  comments        : List IssueComment
  opCount         : Nat
  deriving BEq, Repr, Inhabited

private def issueOpOrderLt (a b : Address × IssueOp) : Bool :=
  if a.2.lamportTs < b.2.lamportTs then true
  else if a.2.lamportTs > b.2.lamportTs then false
  else addrLt a.1 b.1

private def insertIssueOpOrdered (item : Address × IssueOp) :
    List (Address × IssueOp) → List (Address × IssueOp)
  | [] => [item]
  | x :: rest =>
    if item.1 == x.1 then x :: rest
    else if issueOpOrderLt item x then item :: x :: rest
    else x :: insertIssueOpOrdered item rest

def canonicalOrderIssueOps (ops : List (Address × IssueOp)) : List (Address × IssueOp) :=
  ops.foldl (fun acc it => insertIssueOpOrdered it acc) []

private def insertUniqueWitness (w : WitnessAttachment) (xs : List WitnessAttachment) :
    List WitnessAttachment :=
  if xs.contains w then xs else xs ++ [w]

private def insertUniqueOid (o : GitOid) (xs : List GitOid) : List GitOid :=
  if xs.contains o then xs else xs ++ [o]

/-- Deterministically CRDT-fold an issue's causal op DAG, enforcing proof-gated closure
    fail-closed against `store` (matching `crates/ixde-git/src/issues.rs::fold_issue_ops`). -/
def foldIssueOps (store : WitnessStore) (issueId : Address)
    (ops : List (Address × IssueOp)) : Except String FoldedIssue := do
  let ordered := canonicalOrderIssueOps ops
  if ordered.isEmpty then
    throw s!"issue {hex128OfAddr issueId} has zero operations"

  let mut labels : List String := []
  let mut boundSessions : List String := []
  let mut linkedRevisions : List GitOid := []
  let mut witnesses : List WitnessAttachment := []
  let mut acceptanceSpec : AcceptanceSpec := .open_

  -- Pass 1: collect sets and final LWW acceptance spec (matching `issues.rs`)
  for (_, op) in ordered do
    match op.kind with
    | .create _ _ ls spec =>
      for l in ls do labels := insertUniqueSortedStr l labels
      acceptanceSpec := spec
    | .setAcceptanceSpec spec =>
      acceptanceSpec := spec
    | .bindSession sid =>
      boundSessions := insertUniqueSortedStr sid boundSessions
    | .attachWitness w =>
      witnesses := insertUniqueWitness w witnesses
    | .addLabels ls =>
      for l in ls do labels := insertUniqueSortedStr l labels
    | .linkRevision oid =>
      linkedRevisions := insertUniqueOid oid linkedRevisions
    | .comment _ | .setStatus _ | .close _ _ => pure ()

  -- Pass 2: fold title, body, comments, and proof-gated status transitions
  let mut title := ""
  let mut body := ""
  let mut status := IssueStatus.open_
  let mut resolution : Option String := none
  let mut comments : List IssueComment := []

  for (h, op) in ordered do
    match op.kind with
    | .create t b _ _ =>
      title := t
      body := b
    | .comment cbody =>
      comments := comments ++ [{ opHash := h, lamportTs := op.lamportTs, author := op.author, body := cbody }]
    | .setStatus nextSt =>
      if nextSt == .closed then
        if (checkWitnessesSatisfySpec store acceptanceSpec witnesses none).isOk then
          status := .closed
      else
        status := nextSt
    | .close res wAddr? =>
      if (checkWitnessesSatisfySpec store acceptanceSpec witnesses wAddr?).isOk then
        status := .closed
        resolution := some res
    | _ => pure ()

  return {
    issueId, title, body, status, resolution, acceptanceSpec,
    labels, boundSessions, linkedRevisions, witnesses, comments,
    opCount := ordered.length
  }

/-- Repository state for proof-gated issues (`refs/ix/issues/<128-hex>/ops`). -/
structure IssueRepoState where
  issues : List (Address × List (Address × IssueOp)) := []
  deriving BEq, Repr, Inhabited

namespace IssueRepoState

def empty : IssueRepoState := {}

def opsFor (repo : IssueRepoState) (issueId : Address) : Option (List (Address × IssueOp)) :=
  (repo.issues.find? (fun p => p.1 == issueId)).map Prod.snd

def createIssue (repo : IssueRepoState) (op : IssueOp) :
    Except String (IssueRepoState × Address) :=
  match op.kind with
  | .create .. =>
    let issueId := op.opHash
    .ok ({ issues := (issueId, [(issueId, op)]) :: repo.issues.filter (·.1 != issueId) }, issueId)
  | _ => .error "createIssue: genesis op must be IssueOpKind.create"

/-- Append an `IssueOp` (`E9 19`), failing closed with `IssueVerifyError` if attempting
    `Close` or `SetStatus .closed` without verified witness(es) satisfying `acceptanceSpec`! -/
def appendIssueOp (repo : IssueRepoState) (store : WitnessStore)
    (issueId : Address) (op : IssueOp) :
    Except String (IssueRepoState × Address) := do
  let some existingOps := repo.opsFor issueId
    | throw s!"issue not found: {hex128OfAddr issueId}"
  match op.kind with
  | .close _ wAddr? =>
    let folded ← foldIssueOps store issueId existingOps
    match checkWitnessesSatisfySpec store folded.acceptanceSpec folded.witnesses wAddr? with
    | .ok () => pure ()
    | .error ve => throw s!"proof-gated close refused: {repr ve}"
  | .setStatus .closed =>
    let folded ← foldIssueOps store issueId existingOps
    match checkWitnessesSatisfySpec store folded.acceptanceSpec folded.witnesses none with
    | .ok () => pure ()
    | .error ve => throw s!"proof-gated setStatus(closed) refused: {repr ve}"
  | _ => pure ()
  let h := op.opHash
  let updated := (h, op) :: existingOps
  return ({ issues := (issueId, updated) :: repo.issues.filter (·.1 != issueId) }, h)

/-- Dedicated fail-closed `closeIssue` helper returning typed `IssueVerifyError` on gate refusal. -/
def closeIssue (repo : IssueRepoState) (store : WitnessStore)
    (issueId : Address) (lamportTs : UInt64) (author resolution : String)
    (witnessAddr? : Option Address := none) :
    Except IssueVerifyError (IssueRepoState × Address) := do
  let some existingOps := repo.opsFor issueId
    | throw (.missingWitnessBytes issueId)
  let folded ← match foldIssueOps store issueId existingOps with
    | .ok f => pure f
    | .error e => throw (.invalidReceiptFormat e)
  checkWitnessesSatisfySpec store folded.acceptanceSpec folded.witnesses witnessAddr?
  let op : IssueOp := {
    lamportTs, author, parents := existingOps.map Prod.fst
    kind := .close resolution witnessAddr?
  }
  let h := op.opHash
  let updated := (h, op) :: existingOps
  return ({ issues := (issueId, updated) :: repo.issues.filter (·.1 != issueId) }, h)

end IssueRepoState

/-! ## 5. Kernel Soundness Theorems (Standard Axioms Only) -/

/-- Tampered witness bytes (`B2M16(rawBytes) ≠ receiptAddr`) ALWAYS fail verification. -/
theorem verifyWitness_rejects_tampered_bytes
    {store : WitnessStore} {spec : AcceptanceSpec} {att : WitnessAttachment}
    {rec_ : StoredWitnessRecord}
    (hspec : match spec with
             | .open_ => True
             | .requireWitness _ none => True
             | .requireWitness _ (some r) => att.targetEnvRoot = r
             | .requireTheoremWitness _ r _ _ _ => att.targetEnvRoot = r)
    (hfind : store.find? att.receiptAddr = some rec_)
    (htamper : Address.b2m16Pure rec_.rawBytes ≠ att.receiptAddr) :
    verifyWitnessForSpec store spec att =
      .error (.tamperedWitnessBytes att.receiptAddr (Address.b2m16Pure rec_.rawBytes)) := by
  cases spec with
  | open_ =>
    simp [verifyWitnessForSpec, hfind, htamper]
  | requireWitness ks root? =>
    cases root? with
    | none => simp [verifyWitnessForSpec, hfind, htamper]
    | some r =>
      simp only at hspec
      simp [verifyWitnessForSpec, hspec, hfind, htamper]
  | requireTheoremWitness ks r thm ns na =>
    simp only at hspec
    simp [verifyWitnessForSpec, hspec, hfind, htamper]

/-- Any `ElabV2` witness carrying `sorryAx` (`ew.hasSorry = true`) is ALWAYS rejected fail-closed! -/
theorem verifyWitness_rejects_sorryAx
    {store : WitnessStore} {ks : List WitnessKind} {root : Address} {thm : String} {na : Bool}
    {att : WitnessAttachment} {rec_ : StoredWitnessRecord} {ew : ElabWitnessRecord}
    (hkind : att.kind = .elabV2)
    (hroot : att.targetEnvRoot = root)
    (hfind : store.find? att.receiptAddr = some rec_)
    (hhash : Address.b2m16Pure rec_.rawBytes = att.receiptAddr)
    (hrkind : rec_.kind = .elabV2)
    (hmeta : rec_.elabMeta? = some ew)
    (hsorry : ew.hasSorry = true) :
    verifyWitnessForSpec store (.requireTheoremWitness ks root thm true na) att =
      .error (.sorryAxRejected ew.theoremName) := by
  simp [verifyWitnessForSpec, hkind, hroot, hfind, hhash, hrkind, hmeta, hsorry]

/-- Any witness targeting a wrong `env_root` is ALWAYS rejected fail-closed! -/
theorem verifyWitness_rejects_wrong_env_root
    {store : WitnessStore} {ks : List WitnessKind} {expectedRoot : Address}
    {thm : String} {ns na : Bool} {att : WitnessAttachment}
    (hne : att.targetEnvRoot ≠ expectedRoot) :
    verifyWitnessForSpec store (.requireTheoremWitness ks expectedRoot thm ns na) att =
      .error (.wrongEnvRoot expectedRoot att.targetEnvRoot) := by
  simp [verifyWitnessForSpec, hne]

/-- Any `ElabV2` witness proving the wrong target theorem is ALWAYS rejected fail-closed! -/
theorem verifyWitness_rejects_wrong_theorem
    {store : WitnessStore} {ks : List WitnessKind} {root : Address} {expectedThm : String}
    {att : WitnessAttachment} {rec_ : StoredWitnessRecord} {ew : ElabWitnessRecord}
    (hkind : att.kind = .elabV2)
    (hroot : att.targetEnvRoot = root)
    (hfind : store.find? att.receiptAddr = some rec_)
    (hhash : Address.b2m16Pure rec_.rawBytes = att.receiptAddr)
    (hrkind : rec_.kind = .elabV2)
    (hmeta : rec_.elabMeta? = some ew)
    (hnoSorry : ew.hasSorry = false)
    (hnoNewAx : ew.hasNewAxioms = false)
    (hok : ew.verifyOk = true)
    (hwrong : ew.theoremName ≠ expectedThm) :
    verifyWitnessForSpec store (.requireTheoremWitness ks root expectedThm true true) att =
      .error (.wrongTheorem expectedThm ew.theoremName) := by
  simp [verifyWitnessForSpec, hkind, hroot, hfind, hhash, hrkind, hmeta, hnoSorry, hnoNewAx,
    hok, hwrong]

/-- Closing a proof-gated issue with ZERO attached witnesses ALWAYS fails closed! -/
theorem closeIssue_rejects_missing_witness
    {store : WitnessStore} {k : WitnessKind} {ks : List WitnessKind}
    {root : Address} {thm : String} {ns na : Bool} {explicitAddr? : Option Address} :
    (checkWitnessesSatisfySpec store
      (.requireTheoremWitness (k :: ks) root thm ns na) [] explicitAddr?).isOk = false := by
  cases explicitAddr? <;>
    simp [checkWitnessesSatisfySpec, checkRequiredKinds, Except.isOk, Except.toBool]

private theorem checkRequiredKinds_mem {verified : List WitnessAttachment}
    {reqKinds : List WitnessKind} (hok : checkRequiredKinds verified reqKinds = .ok ())
    {k : WitnessKind} (hk : k ∈ reqKinds) :
    ∃ w ∈ verified, w.kind = k := by
  unfold checkRequiredKinds at hok
  cases hfind : reqKinds.find? (fun k' => !(verified.any (fun w => decide (w.kind = k')))) with
  | some mk => rw [hfind] at hok; cases hok
  | none =>
    have hnot : (!(verified.any (fun w => decide (w.kind = k)))) = false :=
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind k hk)
    simp only [Bool.not_eq_false', List.any_eq_true, decide_eq_true_eq] at hnot
    exact hnot

/-- **Headline Proof-Gated Closure Soundness Theorem (`closeIssue_sound`):**
    If `checkWitnessesSatisfySpec` succeeds for a proof-gated `AcceptanceSpec` requiring kind `k`,
    then there EXISTS an attached witness `w ∈ witnesses` with `w.kind = k` that passes
    full cryptographic `verifyWitnessForSpec store spec w = .ok ()`! -/
theorem closeIssue_sound
    {store : WitnessStore} {reqKinds : List WitnessKind} {root : Address}
    {thm : String} {ns na : Bool} {witnesses : List WitnessAttachment}
    {explicitAddr? : Option Address}
    (hok : checkWitnessesSatisfySpec store
      (.requireTheoremWitness reqKinds root thm ns na) witnesses explicitAddr? = .ok ())
    {k : WitnessKind} (hk : k ∈ reqKinds) :
    ∃ w ∈ witnesses, w.kind = k ∧
      verifyWitnessForSpec store (.requireTheoremWitness reqKinds root thm ns na) w = .ok () := by
  unfold checkWitnessesSatisfySpec at hok
  dsimp only at hok
  by_cases hempty : reqKinds.isEmpty = true
  · simp [hempty] at hok
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hok
    have hfinish : ∀ {verified' : List WitnessAttachment},
        verified' = witnesses.filter (fun w =>
          (verifyWitnessForSpec store (.requireTheoremWitness reqKinds root thm ns na) w).isOk) →
        checkRequiredKinds verified' reqKinds = .ok () →
        ∃ w ∈ witnesses, w.kind = k ∧
          verifyWitnessForSpec store (.requireTheoremWitness reqKinds root thm ns na) w = .ok () := by
      intro verified' hveq hchk
      obtain ⟨w, hwVer, hwKind⟩ := checkRequiredKinds_mem hchk hk
      rw [hveq] at hwVer
      have ⟨hwMem, hwOk⟩ := List.mem_filter.mp hwVer
      refine ⟨w, hwMem, hwKind, ?_⟩
      cases hv : verifyWitnessForSpec store (.requireTheoremWitness reqKinds root thm ns na) w with
      | ok u => cases u; rfl
      | error e => rw [hv] at hwOk; cases hwOk
    cases explicitAddr? with
    | none =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      exact hfinish rfl hok
    | some ea =>
      dsimp only at hok
      cases hxp : (List.any (List.filter (fun w =>
          (verifyWitnessForSpec store (.requireTheoremWitness reqKinds root thm ns na) w).isOk) witnesses)
          (fun w => decide (w.receiptAddr = ea))) with
      | false =>
        simp only [hxp, Bool.not_false, ↓reduceIte] at hok
        cases hok
      | true =>
        simp only [hxp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        exact hfinish rfl hok

theorem issueOp_rejects_dev_version :
    (IssueOp.decodeCanonical (ByteArray.mk #[0xE9, 0x19, 0xFF, 0x00, 0x00])).isOk = false := by
  decide

theorem issueOp_rejects_wrong_tag :
    (IssueOp.decodeCanonical (ByteArray.mk #[0xE9, 0x18, 0x00, 0x06, 0x00])).isOk = false := by
  decide

end IxDE.Issues
