import LSpec
import Tests.Ix.Kernel.CertifiedEntry
import Ix.Address

/-! # Authentication at Ixon admission

The certified entries at BLAKE3 (`Ixon.Authenticated`) refuse every record
and every blob whose address is not the BLAKE3 hash of its bytes, exactly as
supplied, and derive omitted projection records under the same hash. The
checks run each entry on the reader fixtures re-keyed to their BLAKE3
addresses (`Tests.Ix.Kernel.Reader`):

- a record, and a blob, under a key that is not its hash is refused, as a
  reject, at its position, by both entries;
- an omitted projection is reconstructed under its BLAKE3 address (the pure
  implementation's and the Rust backend's alike), and the entry accepts the
  batch; a supplied projection under another key is refused;
- the accept path is unchanged: the compiler's own records (the frozen
  `lTreeRecords` and `levelRecords`) are authentic as compiled;
- the committed prelude and evidence records (`RoleData.prelude`,
  `RoleData.evidence`), the evidence's blobs and the default table's binding
  section (`RoleData.table`) are keyed by the pure BLAKE3 hashes of their
  committed bytes. -/

open Ix.Kernel.Reader
open Tests.Ix.Kernel.Reader
open Tests.Ix.Kernel.CertifiedEntry (omitted twoKey litRecords)

namespace Tests.Ix.Kernel.Authentication

/-- The records a fixture's stand-in key holds under its BLAKE3 key. -/
def records (cs : List (Address × Ixon.Constant)) : Ix.Kernel.Admission.Records := (rekeyed cs).encoded

/-- `records` with the payload at `position` stored under `key` instead. -/
def rekeyAt (rs : Ix.Kernel.Admission.Records) (position : Nat) (key : Address) : Ix.Kernel.Admission.Records :=
  rs.zipIdx.map fun ((a, b), i) => if i == position then (key, b) else (a, b)

def litBlobs : List (Address × ByteArray) := (rekeyed [(address 42, litEq)] [(address 41, ⟨#[2]⟩)]).blobs

/-! ## Omitted projections are reconstructed and authenticated -/

def reconstructed : List (Address × Ixon.Constant) :=
  match Ixon.Authenticated.reconstruct 16 (rekeyed twoFixture).records |>.toOption with
  | some cs => cs
  | none => []

def omittedConstants : List (Address × Ixon.Constant) :=
  (rekeyed twoFixture).records.filter fun (_, c) => !Ix.Kernel.Ingress.isProjection c.info

def derived : List (Address × Ixon.Constant) :=
  match Ixon.Authenticated.reconstruct 16 omittedConstants |>.toOption with
  | some cs => cs.filter fun (_, c) => Ix.Kernel.Ingress.isProjection c.info
  | none => []

/-! ## The committed prelude, evidence and table are keyed by their hashes -/

def preludeEntries : List (Option Address × Option ByteArray) :=
  (RoleData.prelude ++ RoleData.evidence ++ RoleData.blobs ++
    #[(RoleData.tableAddress, RoleData.table)]).toList.map fun (a, b) =>
      (addressOfHex a, bytesOfHex b)

def suite : LSpec.Spec := do
  LSpec.describe "unauthentic records and blobs are refused" do
    itBool "control: rekeyed definitions accepted by checkBytes"
      ((Ixon.Authenticated.checkBytes builtinBinding limits (records definitions) []).isOk)
    itBool "control: rekeyed definitions accepted by checkBytesProjection"
      ((Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits (records definitions) []).isOk)
    itBool "control: litRecords and litBlobs accepted by checkBytes"
      ((Ixon.Authenticated.checkBytes builtinBinding limits litRecords litBlobs).isOk)
    itBool "record rekeyed to another record's key triggers duplicate" (
      match Ixon.Authenticated.checkBytes builtinBinding limits
          (rekeyAt (records definitions) 1 ((records definitions)[2]!.1)) [] with
      | .error (.duplicate .records 2 _) => true
      | _ => false)
    itBool "record rekeyed to another record's key (prefix) triggers mismatch" (
      match Ixon.Authenticated.checkBytes builtinBinding limits
          ((rekeyAt (records definitions) 1 ((records definitions)[2]!.1)).take 2) [] with
      | .error e@(.mismatch .records 1 a) => a == (records definitions)[2]!.1 && e.outcome == .rejected
      | _ => false)
    itBool "record under stand-in key triggers mismatch" (
      match Ixon.Authenticated.checkBytes builtinBinding limits (rekeyAt (records definitions) 1 (address 11)) [] with
      | .error e@(.mismatch .records 1 a) => a == address 11 && e.outcome == .rejected
      | _ => false)
    itBool "record with trailing byte under own key triggers mismatch" (
      match Ixon.Authenticated.checkBytes builtinBinding limits
          ((records definitions).map fun (a, b) => if a == (rekeyed definitions).rename (address 12) then (a, b.push 0) else (a, b)) [] with
      | .error e@(.mismatch .records 2 a) => a == (rekeyed definitions).rename (address 12) && e.outcome == .rejected
      | _ => false)
    itBool "checkBytesProjection rejects record under stand-in key" (
      match Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits (rekeyAt (records definitions) 0 (address 10)) [] with
      | .error e@(.reconstruction (.admission (.mismatch .records 0 a))) => a == address 10 && e.outcome == .rejected
      | _ => false)
    itBool "blob under stand-in key rejected by checkBytes" (
      match Ixon.Authenticated.checkBytes builtinBinding limits litRecords [(address 41, ⟨#[2]⟩)] with
      | .error e@(.mismatch .blobs 0 a) => a == address 41 && e.outcome == .rejected
      | _ => false)
    itBool "mutated blob bytes under key rejected by checkBytes" (
      match Ixon.Authenticated.checkBytes builtinBinding limits litRecords (litBlobs.map fun (a, _) => (a, ⟨#[3]⟩)) with
      | .error e@(.mismatch .blobs 0 _) => e.outcome == .rejected
      | _ => false)
    itBool "mutated blob bytes under key rejected by checkBytesProjection" (
      match Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits litRecords (litBlobs.map fun (a, _) => (a, ⟨#[3]⟩)) with
      | .error e@(.reconstruction (.admission (.mismatch .blobs 0 _))) => e.outcome == .rejected
      | _ => false)

  LSpec.describe "omitted projections are reconstructed and authenticated" do
    itBool "3 projection records derived for Two" (derived.length == 3)
    itBool "derived projections match blake3Pure and blake3"
      (derived.all fun (a, c) =>
        a == Address.blake3Pure (Ixon.serConstant c) && a == Address.blake3 (Ixon.serConstant c))
    itBool "derived projections match rekeyed twoFixture records"
      (derived.all fun pair => (rekeyed twoFixture).records.contains pair)
    itBool "derived projections point to twoKey"
      (derived.all fun (_, c) => match c.info with
        | .iPrj p => p.block == twoKey
        | .cPrj p => p.block == twoKey
        | _ => false)
    itBool "reconstruction reuses supplied projections unchanged"
      (reconstructed.length == (rekeyed twoFixture).records.length)
    itBool "checkBytesProjection accepts omitted twoFixture"
      ((Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits omitted []).isOk)
    itBool "checkBytesProjection accepts full twoFixture"
      ((Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits (records twoFixture) []).isOk)
    itBool "checkBytesProjection rejects supplied projection under wrong key" (
      match Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits (rekeyAt (records twoFixture) 1 (address 21)) [] with
      | .error e@(.reconstruction (.admission (.mismatch .records 1 a))) => a == address 21 && e.outcome == .rejected
      | _ => false)

  LSpec.describe "compiler records and committed prelude are authentic" do
    itBool "authenticate lTreeStream with blake3Pure"
      ((Ix.Kernel.Admission.authenticate Address.blake3Pure lTreeStream []).isOk)
    itBool "authenticate levelStream with blake3Pure"
      ((Ix.Kernel.Admission.authenticate Address.blake3Pure levelStream []).isOk)
    itBool "lTreeStream keys match blake3"
      (lTreeStream.all fun (a, b) => a == Address.blake3 b)
    itBool "checkBytes accepts lTreeStream"
      ((Ixon.Authenticated.checkBytes builtinBinding limits lTreeStream []).isOk)
    itBool "preludeEntries counts are non-empty and exact"
      (preludeEntries.length ==
          RoleData.prelude.size + RoleData.evidence.size + RoleData.blobs.size + 1 &&
        decide (RoleData.prelude.size > 0) && decide (RoleData.evidence.size > 0))
    itBool "every prelude, evidence, blob, and table entry matches blake3Pure and blake3"
      (preludeEntries.all fun
        | (some a, some b) => a == Address.blake3Pure b && a == Address.blake3 b
        | _ => false)
    itBool "builtinPrelude decoded records match blake3Pure hashes" (
      match builtinPrelude (md := .anon) with
      | .ok pre => pre.records.size == RoleData.prelude.size &&
        pre.evidence.size == RoleData.evidence.size &&
        (pre.records ++ pre.evidence).all fun (a, c) =>
          a == Address.blake3Pure (Ixon.serConstant c)
      | .error _ => false)

/-! ## The theorems, applied -/

example {records : Ix.Kernel.Admission.Records} {blobs : List (Address × ByteArray)} {env : Ix.Kernel.Env .anon}
    (h : Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits records blobs = .ok env) :
    ∃ output, (∀ entry ∈ output, entry.1 = Address.blake3Pure (Ixon.serConstant entry.2)) ∧
      Ix.Kernel.Admission.checkConstantsAt Address.blake3Pure builtinBinding output blobs = .ok env :=
  (Ixon.Authenticated.checkBytesProjection_authentic h).2

end Tests.Ix.Kernel.Authentication
