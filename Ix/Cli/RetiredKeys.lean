module
public import Ix.Address.Pure

/-! # Verification keys for superseded verifier programs

The compiled key precedes the fix for the channel-7 universe override.
The handwritten and aggregation keys precede the version 5 role contract.
A package filename, a supplied key, or an old entry in a release manifest
cannot enable these programs again.
-/

public section

namespace Ix.Cli.RetiredKeys

def retired (digest : String) : Bool :=
  ["177a9e6a73ae43f6e48b5ef18670d882fe7ef3e3159539b86b6bd500a1d5cb7e",
   "01c2e01701a71d4749b8f9682d47535cade7684b1428f4a49c5bb84553545370",
   "80a487cc9ec535c302b8b5acb60cfe07e0da54d70d97d414c0cbeb6474aa0493",
   "94696b1d1d5707afcb396870dc81034d52958955db68823e62589db2d0b0ab52",
   "ca239dd4e6eab14bab8d8364ee075b1c10a1a33c16d6ebb4c8677e222f4e7d26"].contains digest

def checkDigest (digest : String) : Except String Unit :=
  if retired digest then
    .error s!"retired IxVM or aggregation key {digest}. Rebuild and pin the current programs before verifying proofs."
  else pure ()

/-- The aggregate's 80-byte public identity commits to both its leaf key
and its own key, separated by the two 8-byte entry indices. -/
def checkAggregate (allowed : ByteArray) : Except String Unit := do
  unless allowed.size == 80 do throw "invalid aggregate identity length"
  checkDigest (toString (⟨allowed.extract 0 32⟩ : Address))
  checkDigest (toString (⟨allowed.extract 40 72⟩ : Address))

theorem current_of_success {digest : String} (h : checkDigest digest = .ok ()) :
    retired digest = false := by
  cases hr : retired digest
  · rfl
  · simp [checkDigest, hr] at h

/-- The same pure digest selects the release key and excludes retired
programs. A development key without a release pin still faces retirement. -/
def checkDirect (pin : Option (String × Option Nat)) (key : ByteArray) (entry : Nat) :
    Except String Unit :=
  let digest := Address.blake3Pure key
  match checkDigest (toString digest) with
  | .error e => .error e
  | .ok () =>
    match pin with
    | none => .ok ()
    | some (hex, idx) =>
      if Address.fromString hex = some digest ∧ idx = some entry then .ok ()
      else .error "the key bytes or entry index differ from the release pin"

theorem checkDirect_pinned {hex : String} {idx : Option Nat} {key : ByteArray} {entry : Nat}
    (h : checkDirect (some (hex, idx)) key entry = .ok ()) :
    retired (toString (Address.blake3Pure key)) = false ∧
      Address.fromString hex = some (Address.blake3Pure key) ∧ idx = some entry := by
  unfold checkDirect at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i checked
  split at h <;> try contradiction
  rename_i agree
  exact ⟨current_of_success checked, agree⟩

theorem checkDirect_bytes {hex : String} {idx : Option Nat} {key expected : ByteArray} {entry : Nat}
    (h : checkDirect (some (hex, idx)) key entry = .ok ())
    (release : Address.fromString hex = some (Address.blake3Pure expected)) :
    idx = some entry ∧ (key = expected ∨
      (key ≠ expected ∧ Address.blake3Pure key = Address.blake3Pure expected)) := by
  obtain ⟨_, digest, index⟩ := checkDirect_pinned h
  refine ⟨index, ?_⟩
  by_cases eq : key = expected
  · exact .inl eq
  · exact .inr ⟨eq, Option.some.inj (digest.symm.trans release)⟩

end Ix.Cli.RetiredKeys
