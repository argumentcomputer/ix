import IxCC.Crypto.B2M16

/-! # Self-Hosted `IxON v1.0` Wire, `B2M16`, `MerkleV1`, `CommV1`, and `ClaimV1` Verifier

Pure, total, `@[no_rc]`-friendly Lean verifier kernel matching `Ix.Address.B2M16`,
`Ix.Merkle.*V1`, `Ix.Ixon.CommV1`, `Ix.TagRegistry`, and `Ix.ClaimV1` bit-for-bit,
with zero root `Ix` imports, zero `BLAKE3`, zero JSON, and zero `partial`/`unsafe`.

Covers:
1. `TagN(4)` / `[tag0, tag1, 0x01, 0x00]` header validation for `0xE9 xx` & `0xF9 xx`.
2. `64 B` `B2M16` (`BLAKE2b-512`) content-address verification.
3. Single-block `128 B` `MerkleV1` inclusion proofs (`ix/mrk/{leaf,node}/v1`).
4. `CommV1` (`0xE1`) `64 B` secret/payload commitment decoding & opening verification.
5. `ClaimV1` `[0x01, 0x00][validator: TagN(0)]` scope & validator verification
   (allowing `VALIDATOR_COMPILE_V2 = 7` strictly on `VARIANT_COMPILE_CLAIM = 5`). -/

set_option autoImplicit false

namespace IxCC.Verifiers.IxonVerify

open IxCC.Crypto.B2M16

/-! ## Version & `TagN(4)` Header Verification -/

def ixVersionMajor : UInt8 := 0x01
def ixVersionMinor : UInt8 := 0x00

def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i]'h else 0

/-- Known production `IxON v1.0` `[tag0, tag1]` prefixes. -/
def isProductionHeaderTag (b0 b1 : UInt8) : Bool :=
  if b0 == 0xE9 then b1.toNat ≤ 0x13
  else if b0 == 0xF9 then
    b1 == 0x00 || b1 == 0x02 || b1 == 0x10 || b1 == 0x20 || b1 == 0x21 || b1 == 0x22
  else false

/-- Decoded 4-byte `IxON v1.0` `TagN(4)` header `[b0, b1, major, minor]`. -/
structure HeaderV1 where
  tag0 : UInt8
  tag1 : UInt8
  major : UInt8
  minor : UInt8
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse and strictly validate a 4-byte `IxON v1.0` header (`[0xE9|0xF9, kind, 0x01, 0x00]`). -/
def decodeHeaderV1 (bs : ByteArray) : Except String HeaderV1 :=
  if h : bs.size < 4 then
    .error s!"ixon verify: truncated 4-byte header ({bs.size} bytes)"
  else
    let b0 := bs[0]'(by omega)
    let b1 := bs[1]'(by omega)
    let maj := bs[2]'(by omega)
    let min := bs[3]'(by omega)
    if !isProductionHeaderTag b0 b1 then
      .error s!"ixon verify: invalid or non-production tag ({b0.toNat}, {b1.toNat})"
    else if maj != ixVersionMajor || min != ixVersionMinor then
      .error s!"ixon verify: unsupported IxVersion ({maj.toNat}, {min.toNat})"
    else
      .ok { tag0 := b0, tag1 := b1, major := maj, minor := min }

theorem decodeHeaderV1_rejects_short {bs : ByteArray} (h : bs.size < 4) :
    (decodeHeaderV1 bs).isOk = false := by
  unfold decodeHeaderV1; simp [h, Except.isOk, Except.toBool]

theorem decodeHeaderV1_rejects_bad_version {bs : ByteArray} (h : 4 ≤ bs.size)
    (htag : isProductionHeaderTag (bs[0]'(by omega)) (bs[1]'(by omega)) = true)
    (hver : bs[2]'(by omega) ≠ ixVersionMajor ∨ bs[3]'(by omega) ≠ ixVersionMinor) :
    (decodeHeaderV1 bs).isOk = false := by
  unfold decodeHeaderV1
  have hlt : ¬ bs.size < 4 := Nat.not_lt.mpr h
  simp only [hlt, ↓reduceDIte, htag, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hver with h2 | h3
  · have hb : (bs[2]'(by omega) != ixVersionMajor) = true := by
      simp [bne, h2]
    simp [hb, Except.isOk, Except.toBool]
  · have hb : (bs[3]'(by omega) != ixVersionMinor) = true := by
      simp [bne, h3]
    simp [hb, Except.isOk, Except.toBool]

theorem decodeHeaderV1_rejects_legacy_f901 {bs : ByteArray} (h : 4 ≤ bs.size)
    (h0 : bs[0]'(by omega) = 0xF9) (h1 : bs[1]'(by omega) = 0x01) :
    (decodeHeaderV1 bs).isOk = false := by
  unfold decodeHeaderV1
  have hlt : ¬ bs.size < 4 := Nat.not_lt.mpr h
  simp [hlt, isProductionHeaderTag, h0, h1, Except.isOk, Except.toBool]

theorem decodeHeaderV1_rejects_legacy_f911 {bs : ByteArray} (h : 4 ≤ bs.size)
    (h0 : bs[0]'(by omega) = 0xF9) (h1 : bs[1]'(by omega) = 0x11) :
    (decodeHeaderV1 bs).isOk = false := by
  unfold decodeHeaderV1
  have hlt : ¬ bs.size < 4 := Nat.not_lt.mpr h
  simp [hlt, isProductionHeaderTag, h0, h1, Except.isOk, Except.toBool]

/-! ## `64 B` `B2M16` Content-Address Verification -/

/-- True iff `bytes` hashes under `B2M16` (`BLAKE2b-512`) to `expected` (`64 B`). -/
def verifyB2M16Content (bytes : ByteArray) (expected : AddressV1) : Bool :=
  expected.hash.size == 64 && AddressV1.b2m16Pure bytes == expected

theorem verifyB2M16Content_self (bytes : ByteArray) :
    verifyB2M16Content bytes (AddressV1.b2m16Pure bytes) = true := by
  simp [verifyB2M16Content, AddressV1.b2m16Pure_size]

theorem verifyB2M16Content_ok_iff {bytes : ByteArray} {expected : AddressV1} :
    verifyB2M16Content bytes expected = true ↔ AddressV1.b2m16Pure bytes = expected := by
  unfold verifyB2M16Content
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  · intro h
    subst h
    simp [AddressV1.b2m16Pure_size]

/-! ## Single-Block `128 B` `MerkleV1` Inclusion Verification -/

/-- Leaf hash matching `Ix.Merkle.leafHashV1`:
`BLAKE2b-512(personal = "ix/mrk/leaf/v1\0\0", addr[64])`. -/
def leafHashV1 (addr : AddressV1) : AddressV1 :=
  ⟨(hashWithSaltPersonal ByteArray.empty ixMrkLeafPersonal addr.hash).toBytes⟩

/-- Internal node hash matching `Ix.Merkle.nodeHashV1`: exact single-compression
128-byte `BLAKE2b-512(personal = "ix/mrk/node/v1\0\0", left[64] || right[64])`. -/
def nodeHashV1 (left right : AddressV1) : AddressV1 :=
  let l := (Digest64.ofBytes? left.hash).getD Digest64.zero
  let r := (Digest64.ofBytes? right.hash).getD Digest64.zero
  ⟨(hashPair64WithSaltPersonal ByteArray.empty ixMrkNodePersonal l r).toBytes⟩

theorem leafHashV1_size (addr : AddressV1) : (leafHashV1 addr).hash.size = 64 :=
  Digest64.toBytes_size _

theorem nodeHashV1_size (left right : AddressV1) : (nodeHashV1 left right).hash.size = 64 :=
  Digest64.toBytes_size _

/-- One step in a `MerkleV1` inclusion proof: sibling digest and whether sibling is on the left. -/
structure MerkleStepV1 where
  sibling : AddressV1
  isLeft : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Fold a `MerkleV1` path bottom-up from `leaf` (caller passes `leafHashV1` or leaf CV). -/
def evalMerklePathV1 (cur : AddressV1) : List MerkleStepV1 → AddressV1
  | [] => cur
  | step :: rest =>
    let parent :=
      if step.isLeft then nodeHashV1 step.sibling cur
      else nodeHashV1 cur step.sibling
    evalMerklePathV1 parent rest

/-- Check all siblings and endpoints have exact 64-byte length. -/
def merkleStepsWellFormed : List MerkleStepV1 → Bool
  | [] => true
  | s :: rest => s.sibling.hash.size == 64 && merkleStepsWellFormed rest

/-- Verify a `MerkleV1` inclusion proof for raw `leafAddr` against `expectedRoot`. -/
def verifyMerkleProofV1 (expectedRoot leafAddr : AddressV1) (path : List MerkleStepV1) : Bool :=
  expectedRoot.hash.size == 64 &&
  leafAddr.hash.size == 64 &&
  merkleStepsWellFormed path &&
  evalMerklePathV1 (leafHashV1 leafAddr) path == expectedRoot

theorem evalMerklePathV1_size (cur : AddressV1) (path : List MerkleStepV1)
    (hcur : cur.hash.size = 64) : (evalMerklePathV1 cur path).hash.size = 64 := by
  induction path generalizing cur with
  | nil => exact hcur
  | cons s rest ih =>
    unfold evalMerklePathV1
    apply ih
    split <;> exact nodeHashV1_size _ _

theorem verifyMerkleProofV1_iff {expectedRoot leafAddr : AddressV1} {path : List MerkleStepV1} :
    verifyMerkleProofV1 expectedRoot leafAddr path = true ↔
      expectedRoot.hash.size = 64 ∧
      leafAddr.hash.size = 64 ∧
      merkleStepsWellFormed path = true ∧
      evalMerklePathV1 (leafHashV1 leafAddr) path = expectedRoot := by
  unfold verifyMerkleProofV1
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem verifyMerkleProofV1_singleton {leafAddr : AddressV1} (hsz : leafAddr.hash.size = 64) :
    verifyMerkleProofV1 (leafHashV1 leafAddr) leafAddr [] = true := by
  simp [verifyMerkleProofV1, leafHashV1_size, hsz, merkleStepsWellFormed, evalMerklePathV1]

/-! ## `CommV1` (`0xE1`) Verification -/

def commV1TagByte : UInt8 := 0xE1

/-- `CommV1` opening matching `Ix.Ixon.CommV1`: `secret[64] || payload[64]`. -/
structure CommV1 where
  secret : AddressV1
  payload : AddressV1
  deriving BEq, DecidableEq, Repr, Inhabited

def encodeCommV1 (c : CommV1) : ByteArray :=
  c.secret.hash ++ c.payload.hash

def decodeCommV1 (bs : ByteArray) : Except String CommV1 :=
  if bs.size != 128 then
    .error s!"ixon verify: CommV1 expected 128 bytes, got {bs.size}"
  else
    match AddressV1.ofBytesAt? bs 0, AddressV1.ofBytesAt? bs 64 with
    | some s, some p => .ok { secret := s, payload := p }
    | _, _ => .error "ixon verify: CommV1 slice decode failed"

def encodeCommV1Tagged (c : CommV1) : ByteArray :=
  (ByteArray.emptyWithCapacity 129).push commV1TagByte ++ encodeCommV1 c

def decodeCommV1Tagged (bs : ByteArray) : Except String CommV1 :=
  if h : bs.size != 129 then
    .error s!"ixon verify: tagged CommV1 expected 129 bytes, got {bs.size}"
  else
    have h0 : 0 < bs.size := by
      have : bs.size = 129 := by
        simpa [bne_iff_ne] using h
      omega
    if bs[0]'h0 != commV1TagByte then
      .error "ixon verify: tagged CommV1 missing 0xE1 tag"
    else
      decodeCommV1 (bs.extract 1 129)

/-- Verify a `CommV1` opening against expected 64-byte commitment digest (`ix/comm/v1`). -/
def verifyCommV1Opening (expectedCommit : AddressV1) (opening : CommV1) : Bool :=
  expectedCommit.hash.size == 64 &&
  opening.secret.hash.size == 64 &&
  opening.payload.hash.size == 64 &&
  AddressV1.commV1Commit opening.secret opening.payload == expectedCommit

def verifyCommV1TaggedOpening (expectedCommit : AddressV1) (bytes : ByteArray) :
    Except String CommV1 := do
  let c ← decodeCommV1Tagged bytes
  if verifyCommV1Opening expectedCommit c then
    .ok c
  else
    .error "ixon verify: CommV1 opening digest mismatch"

theorem verifyCommV1Opening_self {s p : AddressV1} (hs : s.hash.size = 64) (hp : p.hash.size = 64) :
    verifyCommV1Opening (AddressV1.commV1Commit s p) { secret := s, payload := p } = true := by
  simp [verifyCommV1Opening, AddressV1.commV1Commit_size, hs, hp]

theorem decodeCommV1_encodeCommV1 {c : CommV1}
    (hs : c.secret.hash.size = 64) (hp : c.payload.hash.size = 64) :
    decodeCommV1 (encodeCommV1 c) = .ok c := by
  unfold decodeCommV1 encodeCommV1
  have hsz : (c.secret.hash ++ c.payload.hash).size = 128 := by
    rw [ByteArray.size_append, hs, hp]
  have h0 : AddressV1.ofBytesAt? (c.secret.hash ++ c.payload.hash) 0 = some c.secret := by
    unfold AddressV1.ofBytesAt?
    have hle : 0 + 64 ≤ (c.secret.hash ++ c.payload.hash).size := by rw [hsz]; omega
    simp only [hle, ↓reduceIte, Nat.zero_add]
    have hext : (c.secret.hash ++ c.payload.hash).extract 0 64 = c.secret.hash := by
      apply ByteArray.ext
      rw [ByteArray.data_extract, ByteArray.data_append]
      have hs' : c.secret.hash.data.size = 64 := hs
      rw [show (64 : Nat) = c.secret.hash.data.size from hs'.symm, Array.extract_append_left]
      simp
    rw [hext]
  have h1 : AddressV1.ofBytesAt? (c.secret.hash ++ c.payload.hash) 64 = some c.payload := by
    unfold AddressV1.ofBytesAt?
    have hle : 64 + 64 ≤ (c.secret.hash ++ c.payload.hash).size := by rw [hsz]; omega
    simp only [hle, ↓reduceIte]
    have hext : (c.secret.hash ++ c.payload.hash).extract 64 128 = c.payload.hash := by
      apply ByteArray.ext
      rw [ByteArray.data_extract, ByteArray.data_append]
      have hs' : c.secret.hash.data.size = 64 := hs
      have hp' : c.payload.hash.data.size = 64 := hp
      rw [show (64 : Nat) = c.secret.hash.data.size from hs'.symm,
          show (128 : Nat) = c.secret.hash.data.size + c.payload.hash.data.size by omega]
      rw [Array.extract_append_right]
      simp [hp']
    rw [hext]
  simp [hsz, h0, h1]

/-! ## `ClaimV1` Scope & Validator Verification -/

def flagClaimTag4 : UInt8 := 0xE0

def variantEvalClaim : Nat := 3
def variantCheckClaim : Nat := 4
def variantCheckEnvClaim : Nat := 5
def variantRevealClaim : Nat := 6
def variantContainsClaim : Nat := 7
def variantCatalogClaim : Nat := 8
def variantResourceClaimRetired : Nat := 9
def variantBindingClaim : Nat := 10
def variantCompileClaim : Nat := 13
def variantElabClaim : Nat := 19

def validatorStructural : UInt8 := 0
def validatorErasedLeanRetired : UInt8 := 1
def validatorResourceRetired : UInt8 := 2
def validatorErasedLean : UInt8 := 3
def validatorErasedLeanAssumed : UInt8 := 4
def validatorErasedLeanClass : UInt8 := 5
def validatorCompileV1Retired : UInt8 := 6
def validatorCompileV2 : UInt8 := 7
def validatorErasedLeanModesReserved : UInt8 := 8
def validatorCompileV3Reserved : UInt8 := 9

/-- Expected primary validator ID matching `Ix.Claim.validatorForVariant`. -/
def expectedValidatorForVariant : Nat → Option UInt8
  | 3  => some validatorErasedLean  -- eval
  | 4  => some validatorErasedLean  -- check
  | 5  => some validatorErasedLean  -- checkEnv
  | 6  => some validatorStructural  -- reveal
  | 7  => some validatorStructural  -- contains
  | 8  => some validatorErasedLean  -- catalog
  | 10 => some validatorErasedLean  -- binding
  | 13 => some validatorCompileV2   -- compile (`E8 05`, `VALIDATOR_COMPILE_V2 = 7`)
  | 19 => some validatorErasedLean  -- elab (`E8 0B`)
  | _  => none

/-- Decoded `ClaimV1` header scope (`TagN(4)` flag `0xE` + `[major, minor, validator]`). -/
structure ClaimV1Scope where
  variant : Nat
  major : UInt8
  minor : UInt8
  validator : UInt8
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Validate `(variant, maj, min, val)` after `TagN(4)` flag `0xE` decoding. -/
private def checkClaimV1Scope (variant : Nat) (maj min val : UInt8) : Except String ClaimV1Scope :=
  if variant == variantResourceClaimRetired then
    .error "ixon verify: ClaimV1 variant 9 (resource claim) is retired"
  else if maj != ixVersionMajor || min != ixVersionMinor then
    .error s!"ixon verify: ClaimV1 unsupported version ({maj.toNat}, {min.toNat})"
  else if val == validatorCompileV2 && variant == variantCompileClaim then
    .ok { variant, major := maj, minor := min, validator := val }
  else if val == validatorErasedLeanRetired ||
          val == validatorResourceRetired ||
          val == validatorCompileV1Retired ||
          val == validatorCompileV2 ||
          val == validatorErasedLeanModesReserved ||
          val == validatorCompileV3Reserved then
    .error s!"ixon verify: ClaimV1 retired or reserved validator {val.toNat}"
  else if val.toNat ≥ 18 then
    .error s!"ixon verify: ClaimV1 validator {val.toNat} out of registry range"
  else
    match expectedValidatorForVariant variant with
    | none => .error s!"ixon verify: unknown ClaimV1 variant {variant}"
    | some exp =>
      if val == exp ||
         (val == validatorErasedLeanAssumed && (variant == variantCheckClaim || variant == variantCheckEnvClaim)) ||
         (val == validatorErasedLeanClass && variant == variantCheckEnvClaim) then
        .ok { variant, major := maj, minor := min, validator := val }
      else
        .error s!"ixon verify: ClaimV1 wrong validator {val.toNat} for variant {variant}"

/-- Parse and validate a `ClaimV1` header scope (`putTagN 4 0xE variant` +
`IxVersion = [0x01, 0x00]` + `TagN(0)` validator byte), matching `Ix.ClaimV1.getScopeV1`:
- variants `3..7` (`eval..contains`): 1-byte tag `0xE0 | variant` (4 bytes total);
- variants `8..263` (e.g. `catalog=8` -> `E8 00`, `compile=13` -> `E8 05`, `elab=19` -> `E8 0B`):
  2-byte tag `[0xE8, variant - 8]` (5 bytes total). -/
def decodeClaimV1Scope (bs : ByteArray) : Except String ClaimV1Scope :=
  if h : bs.size < 4 then
    .error s!"ixon verify: truncated ClaimV1 header ({bs.size} bytes)"
  else
    let b0 := bs[0]'(by omega)
    if (b0 &&& 0xF0) != flagClaimTag4 then
      .error s!"ixon verify: bad ClaimV1 flag byte {b0.toNat}"
    else if b0 < 0xE8 then
      let variant := (b0 &&& 0x07).toNat
      let maj := bs[1]'(by omega)
      let min := bs[2]'(by omega)
      let val := bs[3]'(by omega)
      checkClaimV1Scope variant maj min val
    else if b0 == 0xE8 then
      if h5 : bs.size < 5 then
        .error s!"ixon verify: truncated 2-byte TagN(4) ClaimV1 header ({bs.size} bytes)"
      else
        let sub := bs[1]'(by omega)
        let variant := 8 + sub.toNat
        let maj := bs[2]'(by omega)
        let min := bs[3]'(by omega)
        let val := bs[4]'(by omega)
        checkClaimV1Scope variant maj min val
    else
      .error s!"ixon verify: unsupported multi-byte ClaimV1 tag byte {b0.toNat}"

theorem decodeClaimV1Scope_rejects_short {bs : ByteArray} (h : bs.size < 4) :
    (decodeClaimV1Scope bs).isOk = false := by
  unfold decodeClaimV1Scope; simp [h, Except.isOk, Except.toBool]

theorem decodeClaimV1Scope_compile_v2_ok :
    decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x05, 0x01, 0x00, 0x07]) =
      .ok { variant := 13, major := 1, minor := 0, validator := 7 } := rfl

theorem decodeClaimV1Scope_catalog_ok :
    decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x01, 0x00, 0x03]) =
      .ok { variant := 8, major := 1, minor := 0, validator := 3 } := rfl

theorem decodeClaimV1Scope_check_ok :
    decodeClaimV1Scope (ByteArray.mk #[0xE4, 0x01, 0x00, 0x03]) =
      .ok { variant := 4, major := 1, minor := 0, validator := 3 } ∧
    decodeClaimV1Scope (ByteArray.mk #[0xE4, 0x01, 0x00, 0x04]) =
      .ok { variant := 4, major := 1, minor := 0, validator := 4 } :=
  ⟨rfl, rfl⟩

theorem decodeClaimV1Scope_rejects_bad_version :
    (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x05, 0x00, 0x05, 0x07])).isOk = false := rfl

theorem decodeClaimV1Scope_rejects_retired :
    (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x01, 0x00, 0x01])).isOk = false ∧
    (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x01, 0x00, 0x02])).isOk = false ∧
    (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x01, 0x00, 0x06])).isOk = false ∧
    (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x01, 0x00, 0x07])).isOk = false ∧
    (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x01, 0x00, 0x08])).isOk = false ∧
    (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x00, 0x01, 0x00, 0x09])).isOk = false ∧
    (decodeClaimV1Scope (ByteArray.mk #[0xE8, 0x01, 0x01, 0x00, 0x03])).isOk = false ∧
    (decodeClaimV1Scope (ByteArray.mk #[0xED, 0x01, 0x00, 0x07])).isOk = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end IxCC.Verifiers.IxonVerify
