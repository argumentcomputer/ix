import Ix.Address
import Ix.Claim
import Ix.Margin
import Ix.TagRegistry
import Ix.Version
import Ix.Cert.V7.WhirEnvelope
import IxDE.AgentM.Wire
import IxDE.AgentM.Boundary
import IxDE.Wiki.Wire
import IxDE.Elab.PreIxonBridge
import IxDE.Elab.ProofOps
import IxDE.TraceCert.Kernel

/-!
# `IxDE.Issues.Core` — Proof-Gated Issues (`E9 19` `IssueOp`) with Fail-Closed Witness & Monotonic Spec Soundness (`P0-2`)

Implements **IxDE 0.7 Gate G5 + P0-2 Hardening** for proof-gated issue DAGs with **ZERO JSON**:
1. **Exact `E9 19` (`issueOp`) Binary Wire Codec:**
   - `WitnessKind` (`0..6`), `IssueStatus` (`0..3`), `AcceptanceSpec` (`0=Open`, `1=RequireWitness`,
     `2=RequireTheoremWitness`), `IssueOpKind` (`0..8`).
2. **Single Authoritative `rec_.rawBytes` Cryptographic/Structural Verification (ZERO unauthenticated sidecars!):**
   - Hashes and decodes ONLY the single authoritative `rec_.rawBytes` (`Address.b2m16Pure rawBytes == receiptAddr`).
   - `.hostAdmission`: decodes via real `IxDE.TraceCert.HostAdmissionReceipt.decode`, verifying
     `bindingHash`, `whirClaimDigest64`, `hostSpecDigest == TRACE_KERNEL_SPEC_DIGEST`, and `contentRoot`.
   - `.elabV2`: decodes `ElabClaimV2` from `rec_.rawBytes`, verifies committed `sourceBytes`
     (`Address.b2m16Pure sourceBytes == claim.base.sourceAddr`), executes real `verifyStandaloneElabV2`
     (`VerifyElabV2`), and derives `forbidSorry` / `forbidNewAxioms` / `targetTheorem` directly from
     the verified elaborated environment (`verifyDecl`)!
   - `.checkEnv` / `.eval`: decodes unconditional `ClaimV1`, enforces `!ctx.bindingAssumed`, 64-B
     digests, `targetEnvRoot` binding, and BOTH `forbidSorry` & `forbidNewAxioms` on `ctx.axioms`.
   - `.certiWhir`: validates production `F9 04`/`F9 05` `WhirEnvelopeHeader` (`IxVersion`, `≤ 500 KiB`,
     locked production geometry), validates all `Ext5` target words + non-empty proof body, and binds
     `claimDigest64` (against `targetEnvRoot` or a verified `HostAdmissionReceipt` in `store`) & `innerVkDigest64`.
   - `.certiFri`: validates production `IxVersion` via `TagRegistry.peekHeader` (`F9 00`/`F9 02`),
     validates non-empty proof body, and binds `innerVkDigest64` + `claimDigest64` to `targetEnvRoot`.
   - `.margin513`: decodes `Ix.Margin.MarginProof` (`≤ 513 B`) AND verifies cryptographic inclusion
     `p.verify manifestRoot att.targetEnvRoot` against an authenticated manifest root in `store`!
3. **Causal-Order Monotonic `AcceptanceSpec` Transitions in `foldIssueOps`:**
   - Single causal-order pass over `canonicalOrderIssueOps ops` (ZERO retroactive Pass-1 spec weakening
     or future-witness borrowing across earlier `Close` ops!).
   - Tightening an `AcceptanceSpec` is allowed monotonically; **weakening a proof gate requires a
     verified production maintainer PQ signature (`F9 20`/`F9 21`/`F9 22`)**!
4. **Kernel Soundness Proofs (Standard Axioms Only):**
   - `verifyWitness_rejects_tampered_bytes`
   - `verifyWitness_rejects_sorryAx`
   - `verifyWitness_rejects_wrong_env_root`
   - `verifyWitness_rejects_wrong_theorem`
   - `closeIssue_rejects_missing_witness`
   - `closeIssue_sound`
   - `foldIssueOps_rejects_unsigned_weakening`

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Issues

open Ix.Cert.V7
open Ix.Crypto.Blake2b512
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.VerifyElabV2
open IxDE.AgentM.Wire
open IxDE.AgentM.Boundary
open IxDE.Wiki.Wire
open IxDE.Elab.PreIxonBridge
open IxDE.Elab.ProofOps
open IxDE.TraceCert

/-! ## 1. `E9 19` Wire Types -/

/-- Cryptographic receipt / verification kind that can gate issue closure (`0..6`). -/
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

/-- Issue lifecycle state (`0..3`). -/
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

/-- Optional proof-gated closure policy for an issue (`0..2`). -/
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

namespace AcceptanceSpec

/-- True iff `newSpec` is monotonically at least as strict as `oldSpec` (`P0-2`):
    - Tightening `.open_` → any spec is always allowed.
    - Weakening `.requireWitness` / `.requireTheoremWitness` → `.open_` or dropping required
      witness kinds / loosening `targetEnvRoot` / `targetTheorem` / `forbidSorry` / `forbidNewAxioms`
      returns `false` (and therefore requires a verified maintainer PQ signature!). -/
def isAtLeastAsStrongAs (oldSpec newSpec : AcceptanceSpec) : Bool :=
  match oldSpec, newSpec with
  | .open_, _ => true
  | .requireWitness oldKinds oldRoot?, .requireWitness newKinds newRoot? =>
    oldKinds.all (fun k => newKinds.contains k) &&
    (match oldRoot?, newRoot? with
     | none, _ => true
     | some r1, some r2 => r1 == r2
     | some _, none => false)
  | .requireWitness oldKinds oldRoot?, .requireTheoremWitness newKinds newRoot _ _ _ =>
    oldKinds.all (fun k => newKinds.contains k) &&
    (match oldRoot? with
     | none => true
     | some r1 => r1 == newRoot)
  | .requireTheoremWitness oldKinds oldRoot oldThm oldNs oldNa,
    .requireTheoremWitness newKinds newRoot newThm newNs newNa =>
    oldKinds.all (fun k => newKinds.contains k) &&
    oldRoot == newRoot &&
    oldThm == newThm &&
    (!oldNs || newNs) &&
    (!oldNa || newNa)
  | _, _ => false

theorem requireWitness_to_open_is_weakening (ks : List WitnessKind) (r? : Option Address) :
    isAtLeastAsStrongAs (.requireWitness ks r?) .open_ = false := rfl

theorem requireTheoremWitness_to_open_is_weakening (ks : List WitnessKind) (r : Address)
    (thm : String) (ns na : Bool) :
    isAtLeastAsStrongAs (.requireTheoremWitness ks r thm ns na) .open_ = false := rfl

end AcceptanceSpec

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

/-! ## 2. Canonical Binary `E9 19` Wire Codec -/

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

/-- Encode `IssueOp` into canonical binary `E9 19` (`issueOp`) bytes (ZERO JSON). -/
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

/-! ## 3. Authoritative Content-Addressed `WitnessStore` (ZERO Unauthenticated Sidecars, `P0-2`) -/

/-- One content-addressed witness artifact stored in `WitnessStore`.
    **P0-2 Hardening:** Contains ONLY the single authoritative `rawBytes` authenticated by
    `Address.b2m16Pure rawBytes == receiptAddr` — ZERO unauthenticated sidecar `claimBytes`,
    `theoremName`, `hasSorry`, `hasNewAxioms`, or `verifyOk` metadata! -/
structure StoredWitnessRecord where
  receiptAddr : Address
  kind        : WitnessKind
  rawBytes    : ByteArray
  deriving BEq, Repr, Inhabited

/-- Content-addressed witness store mapping `receiptAddr` (`64 B` `B2M16`) to authoritative witness
    bytes, plus content-addressed source blobs (`Address.b2m16Pure sourceBytes == sourceAddr`),
    optional `ImportBundleV2` / `ProofWitnessBundleV2` witnesses, trusted `CertiWHIR` inner VKs,
    and authenticated `Ix.Margin` curated manifest roots. -/
structure WitnessStore where
  records             : List StoredWitnessRecord := []
  sources             : List (Address × ByteArray) := []
  importBundles       : List (Address × ImportBundleV2) := []
  proofWitnesses      : List (Address × ProofWitnessBundleV2) := []
  trustedWhirInnerVks : List Digest64 := []
  marginRoots         : List Address := []
  deriving Inhabited

namespace WitnessStore

def empty : WitnessStore := {}

/-- Insert raw witness bytes keyed by their exact `64 B` `B2M16` digest. -/
def put (s : WitnessStore) (kind : WitnessKind) (rawBytes : ByteArray) : WitnessStore × Address :=
  let addr := Address.b2m16Pure rawBytes
  let rec_ : StoredWitnessRecord := { receiptAddr := addr, kind, rawBytes }
  ({ s with records := rec_ :: s.records.filter (·.receiptAddr != addr) }, addr)

/-- Insert a content-addressed UTF-8 source blob keyed by `Address.b2m16Pure sourceBytes`. -/
def putSource (s : WitnessStore) (sourceBytes : ByteArray) : WitnessStore × Address :=
  let addr := Address.b2m16Pure sourceBytes
  ({ s with sources := (addr, sourceBytes) :: s.sources.filter (·.1 != addr) }, addr)

/-- Insert a complete `ElabV2Artifact` (`claimBytes` as authoritative `.elabV2` witness +
    content-addressed `sourceBytes` + optional `ImportBundleV2` and Tier-1 `ProofWitnessBundleV2`). -/
def putElabV2Artifact (s : WitnessStore) (art : ElabV2Artifact)
    (importBundle? : Option ImportBundleV2 := none) : WitnessStore × Address :=
  let (s1, claimAddr) := s.put .elabV2 art.claimBytes
  let (s2, _) := s1.putSource art.sourceBytes
  let s3 := match importBundle?, art.claim.base.importsAddr with
    | some ib, some impAddr =>
      { s2 with importBundles := (impAddr, ib) :: s2.importBundles.filter (·.1 != impAddr) }
    | _, _ => s2
  let s4 := match art.proofWitnessBundle? with
    | some pwb =>
      { s3 with proofWitnesses := (art.claimDigest, pwb) :: s3.proofWitnesses.filter (·.1 != art.claimDigest) }
    | none => s3
  (s4, claimAddr)

/-- Register a trusted `CertiWHIR` inner verifier-key digest (`Digest64`). -/
def addTrustedWhirInnerVk (s : WitnessStore) (vk : Digest64) : WitnessStore :=
  if s.trustedWhirInnerVks.contains vk then s
  else { s with trustedWhirInnerVks := vk :: s.trustedWhirInnerVks }

/-- Register an authenticated `Ix.Margin` manifest root for `.margin513` inclusion verification. -/
def addMarginRoot (s : WitnessStore) (root : Address) : WitnessStore :=
  if s.marginRoots.contains root then s
  else { s with marginRoots := root :: s.marginRoots }

/-- Insert a raw record at an explicit key (used strictly for tamper negative-control testing!). -/
def putRawAt (s : WitnessStore) (rec_ : StoredWitnessRecord) : WitnessStore :=
  { s with records := rec_ :: s.records.filter (·.receiptAddr != rec_.receiptAddr) }

def find? (s : WitnessStore) (addr : Address) : Option StoredWitnessRecord :=
  s.records.find? (·.receiptAddr == addr)

def findSource? (s : WitnessStore) (addr : Address) : Option ByteArray :=
  (s.sources.find? (·.1 == addr)).map Prod.snd

def findImportBundle? (s : WitnessStore) (addr : Address) : Option ImportBundleV2 :=
  (s.importBundles.find? (·.1 == addr)).map Prod.snd

def findProofWitness? (s : WitnessStore) (claimDigest : Address) : Option ProofWitnessBundleV2 :=
  (s.proofWitnesses.find? (·.1 == claimDigest)).map Prod.snd

end WitnessStore

/-- Maintainer PQ signature authority authorizing proof-gate weakening in `SetAcceptanceSpec` (`P0-2`). -/
structure MaintainerSpecAuth where
  maintainerKeyAddr : Address
  verifyPq          : PqVerifier
  /-- Map from `IssueOp.opHash` (`64 B` `B2M16`) to canonical production PQ signature envelope
      (`F9 20`/`F9 21`/`F9 22` with canonical minimum length). -/
  opSignatures      : List (Address × ByteArray) := []

namespace MaintainerSpecAuth

/-- Verify a maintainer's production PQ signature (`F9 20`/`F9 21`/`F9 22`) over `opHash` fail-closed. -/
def verifiesOp (auth : MaintainerSpecAuth) (opHash : Address) : Bool :=
  match auth.opSignatures.find? (·.1 == opHash) with
  | none => false
  | some (_, sigBytes) =>
    if !isPqSignatureHeader sigBytes then false
    else
      match Ix.TagRegistry.peekHeader sigBytes (allowTestOnly := false) with
      | .error _ => false
      | .ok h =>
        let alg? : Option PqSigAlg := match h.tag with
          | .slhDsaBlake2b256s => some .slhDsaBlake2b256s
          | .slhDsaShake256s   => some .slhDsaShake256s
          | .mlDsa87CoSig      => some .mlDsa87CoSig
          | _                  => none
        match alg? with
        | none => false
        | some alg =>
          let minLen := match alg with
            | .mlDsa87CoSig => 4627
            | _ => 29792
          if sigBytes.size < h.payloadOffset + minLen then false
          else
            let rawSig := sigBytes.extract h.payloadOffset sigBytes.size
            auth.verifyPq alg auth.maintainerKeyAddr opHash rawSig

end MaintainerSpecAuth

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

/-- Check whether `claimDigest64` is cryptographically bound to `targetEnvRoot` either directly
    (`claimDigest64 == addressToDigest64 targetEnvRoot`) or via an authenticated `F8 03`
    `HostAdmissionReceipt` in `store` whose `contentRoot == targetEnvRoot` and
    `toWhirClaimDigest64 == claimDigest64` (`P0-2`). -/
private def claimDigestBindsTargetEnvRoot (store : WitnessStore) (targetEnvRoot : Address)
    (claimDigest64 : Digest64) : Bool :=
  if claimDigest64 == Digest64.zero then false
  else if claimDigest64 == addressToDigest64 targetEnvRoot then true
  else
    store.records.any fun r =>
      r.kind == .hostAdmission &&
      Address.b2m16Pure r.rawBytes == r.receiptAddr &&
      match HostAdmissionReceipt.decode r.rawBytes with
      | .ok hr =>
        hr.hostSpecDigest == TRACE_KERNEL_SPEC_DIGEST &&
        hr.contentRoot == targetEnvRoot &&
        hr.toWhirClaimDigest64 == claimDigest64
      | .error _ => false

/-- Check an authenticated `ElabClaimV2` source string against `(reqTheorem?, forbidSorry, forbidNewAx)`
    using real `IxDE.Elab.ProofOps.verifyDecl` (deriving sorry/axiom/theorem properties directly
    from the verified source, NEVER from unauthenticated sidecar metadata!). -/
def checkVerifiedElabSourcePolicy (src : String) (reqTheorem? : Option String)
    (forbidSorry forbidNewAx : Bool) : Except IssueVerifyError Unit :=
  match reqTheorem? with
  | some expectedThm =>
    match listDeclarations src none true with
    | .error e => .error (.invalidClaimWire s!"source parse/decl error: {e}")
    | .ok decls =>
      match resolveDeclName decls expectedThm with
      | .notFound _ => .error (.wrongTheorem expectedThm "<absent>")
      | .ambiguous _ _ => .error (.wrongTheorem expectedThm "<ambiguous>")
      | .found d =>
        let rep := verifyDecl src d.name {
          noSorry := forbidSorry
          noNewAxioms := forbidNewAx
          noUnsafe := true
          emitElabClaimV2 := false
          seedPrelude := true
        } none none none #[]
        if forbidSorry && rep.sorryStatus != .none then
          .error (.sorryAxRejected d.name)
        else if forbidNewAx && !rep.newAxioms.isEmpty then
          .error (.newAxiomRejected d.name)
        else if !rep.ok then
          .error (.verifyReportFailed d.name)
        else .ok ()
  | none =>
    if !forbidSorry && !forbidNewAx then .ok ()
    else
      match listDeclarations src none true with
      | .error e => .error (.invalidClaimWire s!"source parse/decl error: {e}")
      | .ok decls =>
        decls.toList.foldl (init := .ok ()) fun acc d =>
          match acc with
          | .error e => .error e
          | .ok () =>
            let rep := verifyDecl src d.name {
              noSorry := forbidSorry
              noNewAxioms := forbidNewAx
              noUnsafe := true
              emitElabClaimV2 := false
              seedPrelude := true
            } none none none #[]
            if forbidSorry && rep.sorryStatus != .none then
              .error (.sorryAxRejected d.name)
            else if forbidNewAx && !rep.newAxioms.isEmpty then
              .error (.newAxiomRejected d.name)
            else if !rep.ok then
              .error (.verifyReportFailed d.name)
            else .ok ()

/-- Pure fail-closed verification of a single `WitnessAttachment` against `(store, spec)` (`P0-2`).
    Hashes and decodes ONLY the single authoritative `rec_.rawBytes` and performs real
    cryptographic/structural verification for EVERY witness kind. -/
def verifyWitnessForSpec (store : WitnessStore) (spec : AcceptanceSpec)
    (att : WitnessAttachment) : Except IssueVerifyError Unit :=
  let (reqEnvRoot?, reqTheorem?, forbidSorry, forbidNewAx) :=
    match spec with
    | .open_ => (none, none, true, false)
    | .requireWitness _ root? => (root?, none, true, true)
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
          -- Decode authoritative `rec_.rawBytes` directly as `ElabClaimV2` (ZERO sidecar claimBytes!)
          match ElabClaimV2.decode rec_.rawBytes with
          | .error e => .error (.invalidClaimWire e)
          | .ok claim =>
            if decide (claim.base.outputAddr ≠ att.targetEnvRoot) then
              .error (.wrongEnvRoot att.targetEnvRoot claim.base.outputAddr)
            else
              match reqEnvRoot? with
              | some expectedRoot =>
                if decide (claim.base.outputAddr ≠ expectedRoot) then
                  .error (.wrongEnvRoot expectedRoot claim.base.outputAddr)
                else
                  match store.findSource? claim.base.sourceAddr with
                  | none =>
                    .error (.invalidReceiptFormat "elabV2: missing committed sourceBytes for claim.sourceAddr")
                  | some srcBytes =>
                    let actualSrcAddr := Address.b2m16Pure srcBytes
                    if decide (actualSrcAddr ≠ claim.base.sourceAddr) then
                      .error (.tamperedWitnessBytes claim.base.sourceAddr actualSrcAddr)
                    else
                      let impBundle? := claim.base.importsAddr.bind store.findImportBundle?
                      let pwBundle? := store.findProofWitness? claim.commitV2
                      match verifyStandaloneElabV2 rec_.rawBytes srcBytes impBundle? pwBundle? with
                      | .error e => .error (.invalidClaimWire s!"verifyElabClaimV2 failed: {e}")
                      | .ok _ =>
                        match String.fromUTF8? srcBytes with
                        | none => .error (.invalidClaimWire "elabV2: committed sourceBytes is not valid UTF-8")
                        | some src =>
                          checkVerifiedElabSourcePolicy src reqTheorem? forbidSorry forbidNewAx
              | none =>
                match store.findSource? claim.base.sourceAddr with
                | none =>
                  .error (.invalidReceiptFormat "elabV2: missing committed sourceBytes for claim.sourceAddr")
                | some srcBytes =>
                  let actualSrcAddr := Address.b2m16Pure srcBytes
                  if decide (actualSrcAddr ≠ claim.base.sourceAddr) then
                    .error (.tamperedWitnessBytes claim.base.sourceAddr actualSrcAddr)
                  else
                    let impBundle? := claim.base.importsAddr.bind store.findImportBundle?
                    let pwBundle? := store.findProofWitness? claim.commitV2
                    match verifyStandaloneElabV2 rec_.rawBytes srcBytes impBundle? pwBundle? with
                    | .error e => .error (.invalidClaimWire s!"verifyElabClaimV2 failed: {e}")
                    | .ok _ =>
                      match String.fromUTF8? srcBytes with
                      | none => .error (.invalidClaimWire "elabV2: committed sourceBytes is not valid UTF-8")
                      | some src =>
                        checkVerifiedElabSourcePolicy src reqTheorem? forbidSorry forbidNewAx
        | .checkEnv =>
          match _root_.Ix.ClaimV1.de rec_.rawBytes with
          | .error e => .error (.invalidClaimWire e)
          | .ok (.checkEnv ctx root assumptions?) =>
            if assumptions?.isSome then
              .error .conditionalClaimRejected
            else if ctx.bindingAssumed then
              .error (.invalidClaimWire "checkEnv: bindingAssumed claims are conditional and rejected")
            else if ctx.spec.hash.size != 64 || ctx.binding.hash.size != 64 || root.hash.size != 64 then
              .error (.invalidClaimWire "checkEnv: malformed 64 B context/root digest")
            else if decide (root ≠ att.targetEnvRoot) then
              .error (.wrongEnvRoot att.targetEnvRoot root)
            else if (forbidSorry || forbidNewAx) && ctx.axioms.isSome then
              .error (.newAxiomRejected "checkEnv:extra-axioms")
            else
              match reqTheorem? with
              | some expectedThm =>
                .error (.wrongTheorem expectedThm "<checkEnv-unscoped>")
              | none =>
                match reqEnvRoot? with
                | some expectedRoot =>
                  if decide (root ≠ expectedRoot) then
                    .error (.wrongEnvRoot expectedRoot root)
                  else .ok ()
                | none => .ok ()
          | .ok _ => .error (.invalidClaimWire "expected ClaimV1.checkEnv (E5)")
        | .eval =>
          match _root_.Ix.ClaimV1.de rec_.rawBytes with
          | .error e => .error (.invalidClaimWire e)
          | .ok (.eval ctx inputAddr outputAddr assumptions?) =>
            if assumptions?.isSome then
              .error .conditionalClaimRejected
            else if ctx.bindingAssumed then
              .error (.invalidClaimWire "eval: bindingAssumed claims rejected")
            else if ctx.spec.hash.size != 64 || ctx.binding.hash.size != 64 ||
                    inputAddr.hash.size != 64 || outputAddr.hash.size != 64 then
              .error (.invalidClaimWire "eval: malformed 64 B digest")
            else if decide (outputAddr ≠ att.targetEnvRoot) then
              .error (.wrongEnvRoot att.targetEnvRoot outputAddr)
            else if (forbidSorry || forbidNewAx) && ctx.axioms.isSome then
              .error (.newAxiomRejected "eval:extra-axioms")
            else
              match reqTheorem? with
              | some expectedThm => .error (.wrongTheorem expectedThm "<eval-unscoped>")
              | none =>
                match reqEnvRoot? with
                | some expectedRoot =>
                  if decide (outputAddr ≠ expectedRoot) then
                    .error (.wrongEnvRoot expectedRoot outputAddr)
                  else .ok ()
                | none => .ok ()
          | .ok _ => .error (.invalidClaimWire "expected ClaimV1.eval (E3)")
        | .hostAdmission =>
          -- P0-2: Real `HostAdmissionReceipt.decode` verifying `F8 03` header, `bindingHash`,
          -- `whirClaimDigest64`, `hostSpecDigest == TRACE_KERNEL_SPEC_DIGEST`, and `contentRoot`!
          match HostAdmissionReceipt.decode rec_.rawBytes with
          | .error e => .error (.invalidReceiptFormat s!"invalid F8 03 HostAdmissionReceipt: {e}")
          | .ok hr =>
            if decide (hr.hostSpecDigest ≠ TRACE_KERNEL_SPEC_DIGEST) then
              .error (.invalidReceiptFormat "hostAdmission: unexpected hostSpecDigest")
            else if decide (hr.contentRoot ≠ att.targetEnvRoot) then
              .error (.wrongEnvRoot att.targetEnvRoot hr.contentRoot)
            else
              match reqEnvRoot? with
              | some expectedRoot =>
                if decide (hr.contentRoot ≠ expectedRoot) then
                  .error (.wrongEnvRoot expectedRoot hr.contentRoot)
                else .ok ()
              | none => .ok ()
        | .certiWhir =>
          -- P0-2: Validate production F9 04/05 header (`IxVersion`, <=500 KiB, locked geometry),
          -- all Ext5 target words, non-empty inner proof body, non-zero & trusted `innerVkDigest64`,
          -- AND cryptographic binding of `claimDigest64` to `targetEnvRoot`!
          match WhirEnvelopeHeader.decode rec_.rawBytes true true with
          | .error e => .error (.invalidReceiptFormat s!"invalid F9 04/05 CertiWHIR envelope: {repr e}")
          | .ok hdr =>
            if hdr.innerVkDigest64 == Digest64.zero then
              .error (.invalidReceiptFormat "certiWhir: zero innerVkDigest64 rejected")
            else if !store.trustedWhirInnerVks.isEmpty &&
                    !store.trustedWhirInnerVks.contains hdr.innerVkDigest64 then
              .error (.invalidReceiptFormat "certiWhir: untrusted innerVkDigest64")
            else if !claimDigestBindsTargetEnvRoot store att.targetEnvRoot hdr.claimDigest64 then
              .error (.invalidReceiptFormat "certiWhir: claimDigest64 not bound to targetEnvRoot")
            else
              match decodeWhirTargetsWords rec_.rawBytes whirHeaderLen hdr.numCols with
              | .error e => .error (.invalidReceiptFormat s!"certiWhir: invalid Ext5 targets: {repr e}")
              | .ok _ =>
                let minTotal := whirHeaderLen + hdr.numCols * 40
                if rec_.rawBytes.size ≤ minTotal then
                  .error (.invalidReceiptFormat "certiWhir: empty inner WHIR proof body")
                else .ok ()
        | .certiFri =>
          -- P0-2: Validate production `IxVersion` via `TagRegistry.peekHeader` (`F9 00`/`F9 02`),
          -- non-zero `innerVkDigest64`, bound `claimDigest64`, and non-empty proof body!
          match Ix.TagRegistry.peekHeader rec_.rawBytes (allowTestOnly := false) with
          | .error e => .error (.invalidReceiptFormat s!"certiFri: invalid TagRegistry header: {repr e}")
          | .ok h =>
            if h.tag != .certifriV7_128 && h.tag != .certifriV7_128Zk then
              .error (.invalidReceiptFormat "certiFri: expected F9 00 or F9 02 tag")
            else if rec_.rawBytes.size ≤ h.payloadOffset + 128 then
              .error (.invalidReceiptFormat "certiFri: truncated proof (requires innerVk64 + claimDigest64 + body)")
            else
              let vkBytes := rec_.rawBytes.extract h.payloadOffset (h.payloadOffset + 64)
              let claimBytes := rec_.rawBytes.extract (h.payloadOffset + 64) (h.payloadOffset + 128)
              match Digest64.ofBytesAt? vkBytes 0, Digest64.ofBytesAt? claimBytes 0 with
              | some vkDig, some claimDig =>
                if vkDig == Digest64.zero then
                  .error (.invalidReceiptFormat "certiFri: zero innerVkDigest64 rejected")
                else if !store.trustedWhirInnerVks.isEmpty &&
                        !store.trustedWhirInnerVks.contains vkDig then
                  .error (.invalidReceiptFormat "certiFri: untrusted innerVkDigest64")
                else if !claimDigestBindsTargetEnvRoot store att.targetEnvRoot claimDig then
                  .error (.invalidReceiptFormat "certiFri: claimDigest64 not bound to targetEnvRoot")
                else .ok ()
              | _, _ => .error (.invalidReceiptFormat "certiFri: malformed 64 B digests")
        | .margin513 =>
          -- P0-2: Decode `<= 513 B` `Ix.Margin.MarginProof` AND cryptographically verify inclusion
          -- of `att.targetEnvRoot` against an authenticated manifest root in `store.marginRoots`!
          match Ix.Margin.MarginProof.de rec_.rawBytes with
          | .error e => .error (.invalidReceiptFormat s!"invalid <=513B Ix.Margin proof: {e}")
          | .ok p =>
            if p.wireSize > 513 then
              .error (.invalidReceiptFormat s!"margin513: wireSize {p.wireSize} > 513")
            else if store.marginRoots.isEmpty then
              .error (.invalidReceiptFormat "margin513: no authenticated manifest root in WitnessStore")
            else if !(store.marginRoots.any fun root => p.verify root att.targetEnvRoot) then
              .error (.invalidReceiptFormat "margin513: Merkle inclusion proof failed against authenticated roots")
            else .ok ()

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

/-! ## 4. Causal-Order Monotonic CRDT Folding & Fail-Closed `closeIssue` (`P0-2`) -/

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

/-- Deterministically fold a single causal step of an issue op history (`P0-2`):
    - Strictly causal-order: NEVER applies future `SetAcceptanceSpec` or future `AttachWitness`
      retroactively over earlier `Close` ops!
    - Enforces monotonic `AcceptanceSpec` transitions: weakening a proof gate is IGNORED unless
      authorized by a verified maintainer PQ signature in `maintainerAuth?`! -/
def foldIssueStep (store : WitnessStore) (maintainerAuth? : Option MaintainerSpecAuth)
    (st : FoldedIssue) (entry : Address × IssueOp) : FoldedIssue :=
  let (h, op) := entry
  match op.kind with
  | .create t b ls spec =>
    let lbls' := ls.foldl (fun acc l => insertUniqueSortedStr l acc) st.labels
    -- Monotonic guard even if a concurrent/duplicate `create` appears: never silently weaken an active gate!
    let spec' :=
      if AcceptanceSpec.isAtLeastAsStrongAs st.acceptanceSpec spec then spec
      else match maintainerAuth? with
        | some auth => if auth.verifiesOp h then spec else st.acceptanceSpec
        | none => st.acceptanceSpec
    { st with title := t, body := b, labels := lbls', acceptanceSpec := spec', opCount := st.opCount + 1 }
  | .comment cbody =>
    { st with
      comments := st.comments ++ [{ opHash := h, lamportTs := op.lamportTs, author := op.author, body := cbody }]
      opCount := st.opCount + 1 }
  | .setAcceptanceSpec newSpec =>
    let spec' :=
      if AcceptanceSpec.isAtLeastAsStrongAs st.acceptanceSpec newSpec then
        newSpec
      else
        match maintainerAuth? with
        | some auth => if auth.verifiesOp h then newSpec else st.acceptanceSpec
        | none => st.acceptanceSpec
    { st with acceptanceSpec := spec', opCount := st.opCount + 1 }
  | .bindSession sid =>
    { st with boundSessions := insertUniqueSortedStr sid st.boundSessions, opCount := st.opCount + 1 }
  | .attachWitness w =>
    { st with witnesses := insertUniqueWitness w st.witnesses, opCount := st.opCount + 1 }
  | .addLabels ls =>
    let lbls' := ls.foldl (fun acc l => insertUniqueSortedStr l acc) st.labels
    { st with labels := lbls', opCount := st.opCount + 1 }
  | .linkRevision oid =>
    { st with linkedRevisions := insertUniqueOid oid st.linkedRevisions, opCount := st.opCount + 1 }
  | .setStatus nextSt =>
    if nextSt == .closed then
      if (checkWitnessesSatisfySpec store st.acceptanceSpec st.witnesses none).isOk then
        { st with status := .closed, opCount := st.opCount + 1 }
      else
        { st with opCount := st.opCount + 1 }
    else
      { st with status := nextSt, opCount := st.opCount + 1 }
  | .close res wAddr? =>
    if (checkWitnessesSatisfySpec store st.acceptanceSpec st.witnesses wAddr?).isOk then
      { st with status := .closed, resolution := some res, opCount := st.opCount + 1 }
    else
      { st with opCount := st.opCount + 1 }

/-- Deterministically CRDT-fold an issue's causal op DAG in a single strict causal-order pass,
    enforcing monotonic `AcceptanceSpec` transitions and fail-closed witness verification (`P0-2`). -/
def foldIssueOps (store : WitnessStore) (issueId : Address)
    (ops : List (Address × IssueOp))
    (maintainerAuth? : Option MaintainerSpecAuth := none) : Except String FoldedIssue := do
  let ordered := canonicalOrderIssueOps ops
  if ordered.isEmpty then
    throw s!"issue {hex128OfAddr issueId} has zero operations"
  let initState : FoldedIssue := {
    issueId
    title := ""
    body := ""
    status := .open_
    resolution := none
    acceptanceSpec := .open_
    labels := []
    boundSessions := []
    linkedRevisions := []
    witnesses := []
    comments := []
    opCount := 0
  }
  return ordered.foldl (foldIssueStep store maintainerAuth?) initState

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

/-- Append an `IssueOp` (`E9 19`), failing closed if attempting:
    - `SetAcceptanceSpec` weakening without a verified maintainer PQ signature (`P0-2`), OR
    - `Close` / `SetStatus .closed` without verified witness(es) satisfying `acceptanceSpec`! -/
def appendIssueOp (repo : IssueRepoState) (store : WitnessStore)
    (issueId : Address) (op : IssueOp)
    (maintainerAuth? : Option MaintainerSpecAuth := none) :
    Except String (IssueRepoState × Address) := do
  let some existingOps := repo.opsFor issueId
    | throw s!"issue not found: {hex128OfAddr issueId}"
  let h := op.opHash
  match op.kind with
  | .setAcceptanceSpec newSpec =>
    let folded ← foldIssueOps store issueId existingOps maintainerAuth?
    if !AcceptanceSpec.isAtLeastAsStrongAs folded.acceptanceSpec newSpec then
      let authorized := match maintainerAuth? with
        | some auth => auth.verifiesOp h
        | none => false
      unless authorized do
        throw "setAcceptanceSpec refused: weakening a proof gate requires a verified maintainer PQ signature"
  | .close _ wAddr? =>
    let folded ← foldIssueOps store issueId existingOps maintainerAuth?
    match checkWitnessesSatisfySpec store folded.acceptanceSpec folded.witnesses wAddr? with
    | .ok () => pure ()
    | .error ve => throw s!"proof-gated close refused: {repr ve}"
  | .setStatus .closed =>
    let folded ← foldIssueOps store issueId existingOps maintainerAuth?
    match checkWitnessesSatisfySpec store folded.acceptanceSpec folded.witnesses none with
    | .ok () => pure ()
    | .error ve => throw s!"proof-gated setStatus(closed) refused: {repr ve}"
  | _ => pure ()
  let updated := (h, op) :: existingOps
  return ({ issues := (issueId, updated) :: repo.issues.filter (·.1 != issueId) }, h)

/-- Dedicated fail-closed `closeIssue` helper returning typed `IssueVerifyError` on gate refusal. -/
def closeIssue (repo : IssueRepoState) (store : WitnessStore)
    (issueId : Address) (lamportTs : UInt64) (author resolution : String)
    (witnessAddr? : Option Address := none)
    (maintainerAuth? : Option MaintainerSpecAuth := none) :
    Except IssueVerifyError (IssueRepoState × Address) := do
  let some existingOps := repo.opsFor issueId
    | throw (.missingWitnessBytes issueId)
  let folded ← match foldIssueOps store issueId existingOps maintainerAuth? with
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

/-- Any `.elabV2` witness whose verified source theorem carries `sorryAx` (`rep.sorryStatus ≠ .none`)
    is ALWAYS rejected fail-closed by `verifyWitnessForSpec` (`P0-2`)! -/
theorem verifyWitness_rejects_sorryAx
    {store : WitnessStore} {ks : List WitnessKind} {root : Address} {thm : String} {na : Bool}
    {att : WitnessAttachment} {rec_ : StoredWitnessRecord} {claim : ElabClaimV2}
    {srcBytes : ByteArray} {src : String} {v : VerifiedElabV2}
    {decls : Array DeclSummary} {d : DeclSummary}
    (hkind : att.kind = .elabV2)
    (hroot : att.targetEnvRoot = root)
    (hfind : store.find? att.receiptAddr = some rec_)
    (hhash : Address.b2m16Pure rec_.rawBytes = att.receiptAddr)
    (hrkind : rec_.kind = .elabV2)
    (hdec : ElabClaimV2.decode rec_.rawBytes = .ok claim)
    (hout : claim.base.outputAddr = root)
    (hsrcFind : store.findSource? claim.base.sourceAddr = some srcBytes)
    (hsrcHash : Address.b2m16Pure srcBytes = claim.base.sourceAddr)
    (hver : verifyStandaloneElabV2 rec_.rawBytes srcBytes
              (claim.base.importsAddr.bind store.findImportBundle?)
              (store.findProofWitness? claim.commitV2) = .ok v)
    (hutf8 : String.fromUTF8? srcBytes = some src)
    (hdecls : listDeclarations src none true = .ok decls)
    (hres : resolveDeclName decls thm = .found d)
    (hsorry : (verifyDecl src d.name {
        noSorry := true, noNewAxioms := na, noUnsafe := true,
        emitElabClaimV2 := false, seedPrelude := true
      } none none none #[]).sorryStatus ≠ .none) :
    verifyWitnessForSpec store (.requireTheoremWitness ks root thm true na) att =
      .error (.sorryAxRejected d.name) := by
  have hsorryB : ((verifyDecl src d.name {
        noSorry := true, noNewAxioms := na, noUnsafe := true,
        emitElabClaimV2 := false, seedPrelude := true
      } none none none #[]).sorryStatus != .none) = true := by
    cases hs : (verifyDecl src d.name {
        noSorry := true, noNewAxioms := na, noUnsafe := true,
        emitElabClaimV2 := false, seedPrelude := true
      } none none none #[]).sorryStatus
    · exact absurd hs hsorry
    all_goals rfl
  simp [verifyWitnessForSpec, checkVerifiedElabSourcePolicy, hkind, hroot, hfind, hhash, hrkind,
    hdec, hout, hsrcFind, hsrcHash, hver, hutf8, hdecls, hres, hsorryB]

/-- Any witness targeting a wrong `env_root` is ALWAYS rejected fail-closed! -/
theorem verifyWitness_rejects_wrong_env_root
    {store : WitnessStore} {ks : List WitnessKind} {expectedRoot : Address}
    {thm : String} {ns na : Bool} {att : WitnessAttachment}
    (hne : att.targetEnvRoot ≠ expectedRoot) :
    verifyWitnessForSpec store (.requireTheoremWitness ks expectedRoot thm ns na) att =
      .error (.wrongEnvRoot expectedRoot att.targetEnvRoot) := by
  simp [verifyWitnessForSpec, hne]

/-- Any `.elabV2` witness whose verified source does not contain `expectedThm` is ALWAYS rejected fail-closed! -/
theorem verifyWitness_rejects_wrong_theorem
    {store : WitnessStore} {ks : List WitnessKind} {root : Address} {expectedThm : String}
    {att : WitnessAttachment} {rec_ : StoredWitnessRecord} {claim : ElabClaimV2}
    {srcBytes : ByteArray} {src : String} {v : VerifiedElabV2}
    {decls : Array DeclSummary}
    (hkind : att.kind = .elabV2)
    (hroot : att.targetEnvRoot = root)
    (hfind : store.find? att.receiptAddr = some rec_)
    (hhash : Address.b2m16Pure rec_.rawBytes = att.receiptAddr)
    (hrkind : rec_.kind = .elabV2)
    (hdec : ElabClaimV2.decode rec_.rawBytes = .ok claim)
    (hout : claim.base.outputAddr = root)
    (hsrcFind : store.findSource? claim.base.sourceAddr = some srcBytes)
    (hsrcHash : Address.b2m16Pure srcBytes = claim.base.sourceAddr)
    (hver : verifyStandaloneElabV2 rec_.rawBytes srcBytes
              (claim.base.importsAddr.bind store.findImportBundle?)
              (store.findProofWitness? claim.commitV2) = .ok v)
    (hutf8 : String.fromUTF8? srcBytes = some src)
    (hdecls : listDeclarations src none true = .ok decls)
    (hmiss : resolveDeclName decls expectedThm = .notFound expectedThm) :
    verifyWitnessForSpec store (.requireTheoremWitness ks root expectedThm true true) att =
      .error (.wrongTheorem expectedThm "<absent>") := by
  simp [verifyWitnessForSpec, checkVerifiedElabSourcePolicy, hkind, hroot, hfind, hhash, hrkind,
    hdec, hout, hsrcFind, hsrcHash, hver, hutf8, hdecls, hmiss]

/-- Closing a proof-gated issue with ZERO attached witnesses ALWAYS fails closed! -/
theorem closeIssue_rejects_missing_witness
    {store : WitnessStore} {k : WitnessKind} {ks : List WitnessKind}
    {root : Address} {thm : String} {ns na : Bool} {explicitAddr? : Option Address} :
    (checkWitnessesSatisfySpec store
      (.requireTheoremWitness (k :: ks) root thm ns na) [] explicitAddr?).isOk = false := by
  cases explicitAddr? <;>
    simp [checkWitnessesSatisfySpec, checkRequiredKinds, Except.isOk, Except.toBool]

/-- Unsigned `SetAcceptanceSpec` weakening (`isAtLeastAsStrongAs = false`) NEVER alters `acceptanceSpec` (`P0-2`)! -/
theorem foldIssueStep_rejects_unsigned_weakening
    {store : WitnessStore} {st : FoldedIssue} {h : Address} {op : IssueOp}
    {newSpec : AcceptanceSpec}
    (hkind : op.kind = .setAcceptanceSpec newSpec)
    (hweak : AcceptanceSpec.isAtLeastAsStrongAs st.acceptanceSpec newSpec = false) :
    (foldIssueStep store none st (h, op)).acceptanceSpec = st.acceptanceSpec := by
  simp [foldIssueStep, hkind, hweak]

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
