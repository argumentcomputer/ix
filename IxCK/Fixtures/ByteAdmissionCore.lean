import IxCK.Kernel.Admission
import IxCK.Fixtures.CodecCore
import IxCK.Fixtures.Authentic
import IxCK.Fixtures.Check

/-! Executable definitions and compiled runtime checks for byte admission
(`IxCK.Fixtures.ByteAdmission` adds the proof-bearing `example`s over
`IxCK.Kernel.Admission.Theorems` so `ixck-fixture-tests` does not compile or
link kernel proof modules). -/

open Tests.Ix.Kernel.IxonFixtures Tests.Ix.Kernel.Codec Tests.Ix.Kernel.Authentic

namespace Tests.Ix.Kernel.ByteAdmission

open Ix.Kernel.Admission

def limits : Limits :=
  { maxRecords := 256, maxBlobs := 256, maxTotalBytes := 1048576,
    maxRecordBytes := 65536, maxRecordUnivNodes := 65536 }

def encode (constants : List (Address × Ixon.Constant)) : Records :=
  constants.map fun (address, constant) => (address, Ixon.serConstant constant)

/-- A payload under its fixture-hash key. -/
def authentic (bytes : ByteArray) : Address × ByteArray := (fixtureHash bytes, bytes)

/-- A fixture's records under authentic keys. -/
def sealed (constants : List (Address × Ixon.Constant)) : Records := (rekey fixtureHash constants).encoded

def roundtrip (constants : List (Address × Ixon.Constant)) : Bool :=
  match decodeRecords limits (encode constants) with
  | .ok decoded => decoded == constants
  | .error _ => false

/-- The default role table's section, sealed under the fixture hash. -/
def binding : Binding :=
  let bytes := (Ix.Kernel.Reader.defaultTableBytes.toOption).getD ByteArray.empty
  ⟨fixtureHash bytes, bytes⟩

def check (records : Records) (blobs : List (Address × ByteArray) := []) (bounds : Limits := limits) :
    Except Ix.Kernel.Admission.Error (Ix.Kernel.Env .anon) :=
  checkBytes fixtureHash binding bounds records blobs

/-- The entry's verdict on a fixture sealed under the fixture hash. -/
def accepts (constants : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := []) : Bool :=
  let s := rekey fixtureHash constants blobs
  (check s.encoded s.blobs).isOk

def outcomeOf (constants : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := []) :
    Option Outcome :=
  let s := rekey fixtureHash constants blobs
  match check s.encoded s.blobs with
  | .ok _ => none
  | .error error => some error.outcome

/-- The byte stage's verdict alone: `none` when the batch limits hold, no
key repeats in its table, every key is the hash of its bytes, and every
record decodes canonically within the depth limit (`decodeWithin`: the
per-record limits and the depth limit decline). -/
def failure (records : Records) (blobs : List (Address × ByteArray) := []) (bounds : Limits := limits) :
    Option Ix.Kernel.Admission.ByteError :=
  match preflight bounds records blobs, uniqueKeys records blobs, authenticate fixtureHash records blobs,
      decodeWithin bounds records with
  | .error error, _, _, _ => some error
  | .ok _, .error error, _, _ => some error
  | .ok _, .ok _, .error error, _ => some error
  | .ok _, .ok _, .ok _, .error error => some error
  | .ok _, .ok _, .ok _, .ok _ => none

/-- The certified entry reports the byte stage's failures unchanged. -/
def entryAgrees (records : Records) (blobs : List (Address × ByteArray) := []) (bounds : Limits := limits) : Bool :=
  match failure records blobs bounds, check records blobs bounds with
  | some (.limit resource), .error (.limit resource') => resource == resource'
  | some (.duplicate table position address), .error (.duplicate table' position' address') =>
    table == table' && position == position' && address == address'
  | some (.mismatch table position address), .error (.mismatch table' position' address') =>
    table == table' && position == position' && address == address'
  | some (.decode position address _), .error (.decode position' address' _) =>
    position == position' && address == address'
  | none, .error (.limit _) | none, .error (.duplicate ..) | none, .error (.mismatch ..)
  | none, .error (.decode ..) => false
  | none, _ => true
  | some _, _ => false

def decodeFailureAt (records : Records) (position : Nat) (address : Address)
    (bounds : Limits := limits) : Bool :=
  entryAgrees records [] bounds &&
  match failure records (bounds := bounds) with
  | some (.decode found key _) => found == position && key == address
  | _ => false

/-- The record at `position` passes authentication and fails to decode
there. -/
def decodeFailureOf (records : Records) (position : Nat) (bounds : Limits := limits) : Bool :=
  match records[position]? with
  | some (address, _) => decodeFailureAt records position address bounds
  | none => false

def malformed : Records := [(address 1, ⟨#[]⟩)]

def twice : Records := encode [(address 1, identity), (address 1, identity)]
def blobTwice : List (Address × ByteArray) := [(address 9, ⟨#[1]⟩), (address 9, ⟨#[2]⟩)]

def one : Records := sealed [(address 1, identity)]
def two : Records := sealed [(address 1, identity), (address 2, aliasIdentity)]
def blob : List (Address × ByteArray) := [authentic ⟨#[1, 2, 3]⟩]

/-! ## The strict admission

`checkBytesStrict` is `checkBytes` behind two refusals: a record with more
than `maxRecordLevelParams` universe parameters in a member, and (under
`RolePins.committed`) a table that binds the string-literal support, `True`
or `True.intro` elsewhere than the committed default table. -/

/-- An axiom record `axiom a.{u₀ … u_{n-1}} : Sort 0`. -/
def axiomWith (lvls : UInt64) : Ixon.Constant :=
  ⟨.axio ⟨false, lvls, .sort 0⟩, #[], #[], #[.zero], #[]⟩

-- The pinned roles: a table that moves one of them to another record is
-- refused under `committed` and admitted as bound under `asBound`.
def rebind (t : Ix.Kernel.RoleTable) (r : Ix.Kernel.Role) (a : Address) : Ix.Kernel.RoleTable :=
  { t with bound := t.bound.map fun (s, b) => if s == r then (s, a) else (s, b) }

def sealedBinding (t : Ix.Kernel.RoleTable) : Binding :=
  ⟨fixtureHash t.toBytes, t.toBytes⟩

def strictOn (pins : RolePins) (f : Ix.Kernel.RoleTable → Ix.Kernel.RoleTable) :
    Option (Except Ix.Kernel.Admission.Error (Ix.Kernel.Env .anon)) :=
  match Ix.Kernel.Reader.defaultTable with
  | .ok d => some (checkBytesStrict pins fixtureHash (sealedBinding (f d)) limits [] [])
  | .error _ => none

-- The Géran fallback within its budget. Nested `imax` chains of the form
-- `X (d+1) = imax (X d) (max p q)` blow up exponentially in sublevel count
-- (at depth 24, unbudgeted decomposition uses hundreds of seconds and ~10 GB
-- for a single comparison); beyond the budget the comparison falls back to
-- upstream's branch answer.
def geranChain : Nat → Ix.Kernel.Level
  | 0 => .param 1
  | d + 1 => .imax (geranChain d) (.max (.param (2 * d + 2)) (.param (2 * d + 3)))
def geranMax (d : Nat) : Ix.Kernel.Level := .max (geranChain d) (.param 100000)

-- control: the case the fallback exists for (`RatFunc.liftOn_def`'s levels,
-- `Tests/Ix/Kernel/Reader.lean`) is within the budget and still decided
def subtypeLevel : Ix.Kernel.Level :=
  .max (.imax (.max (.succ (.succ (.param 0))) (.succ (.param 1))) (.param 1)) (.succ .zero)
def eqLevel : Ix.Kernel.Level :=
  .max (.succ (.param 1)) (.imax (.succ (.succ (.param 0))) (.param 1))

/-! ## Runtime checks -/

set_option compiler.extract_closed false in
def runChecks : IO (Nat × Nat) := do
  let r ← Tests.Ix.Kernel.Fixtures.Runner.new "ByteAdmission"
  -- Roundtrip and acceptance
  r.check "roundtrip_canonicalVariants" (roundtrip canonicalVariants)
  -- decoding refuses the axiom with `2^64 - 1` universe parameters, the last variant, there
  r.check "decodeRecords_refuses_addr17" <|
    match decodeRecords limits (encode variants) with
    | .error (.decode position key _) => position + 1 == variants.length && key == address 17
    | _ => false
  r.check "roundtrip_falseStore" (roundtrip falseStore)
  r.check "roundtrip_separatedFalse" (roundtrip separatedFalse)
  r.check "roundtrip_sharedIdentity" (roundtrip [(address 1, sharedIdentity)])
  r.check "roundtrip_mixed"
    (roundtrip [(address 1, identity), (address 2, aliasIdentity), (address 1, sharedIdentity)])
  r.check "accepts_empty" (accepts [])
  r.check "accepts_falseStore" (accepts falseStore)
  r.check "accepts_separatedFalse" (accepts separatedFalse)
  r.check "accepts_sharedIdentity" (accepts [(address 1, sharedIdentity)])
  r.check "accepts_id_alias" (accepts [(address 1, identity), (address 2, aliasIdentity)])
  -- The entry admits a sharing table that is not the canonical one (a slot
  -- referenced once): Ixon v4 does not check the table's canonicity on read.
  r.check "accepts_singleUseSharing" (accepts [(address 1, singleUseSharing)])
  -- The entry is mode-blind: it reads no binder-data section, so a λ whose
  -- node gives it a mode its type's ∀ does not have is accepted as the plain one.
  r.check "accepts_mode_blind_binders" <|
    accepts [(address 1, { identity with
      binders := #[⟨false, 1, 0, #[.never { input := .unique }, .never { result := .borrowed }]⟩] })]
  -- A natural-number literal has one blob, the compiler's: little-endian with no
  -- trailing zero byte, `[0]` for zero. The reader refuses any other (`ECx.natAt`).
  r.check "canonicalNatural_valid" <|
    Ix.Kernel.Reader.canonicalNatural ⟨#[0]⟩ && Ix.Kernel.Reader.canonicalNatural ⟨#[5]⟩ &&
      Ix.Kernel.Reader.canonicalNatural ⟨#[0, 1]⟩ && Ix.Kernel.Reader.canonicalNatural ⟨#[255, 255, 3]⟩
  r.check "canonicalNatural_invalid" <|
    !Ix.Kernel.Reader.canonicalNatural ⟨#[]⟩ && !Ix.Kernel.Reader.canonicalNatural ⟨#[0, 0]⟩ &&
      !Ix.Kernel.Reader.canonicalNatural ⟨#[5, 0]⟩
  -- Outcomes
  r.checkProp "outcome_dup_record" (outcomeOf [(address 1, identity), (address 1, identity)] = some .rejected)
  r.checkProp "outcome_dup_blob"
    (outcomeOf [(address 1, identity)] [(address 9, ⟨#[1]⟩), (address 9, ⟨#[1]⟩)] = some .rejected)
  r.checkProp "outcome_out_of_order_ref"
    (outcomeOf [(address 2, aliasIdentity), (address 1, identity)] = some .declined)
  r.checkProp "outcome_missing_recursor"
    (outcomeOf [(address 3, falseFamily), (address 4, falseProjection)] = some .declined)
  -- Preflight limits
  r.checkProp "preflight_maxRecords_0"
    (failure malformed (bounds := { limits with maxRecords := 0 }) = some (.limit .records))
  r.checkProp "preflight_maxBlobs_0"
    (failure malformed [(address 9, ⟨#[]⟩)] (bounds := { limits with maxBlobs := 0 }) = some (.limit .blobs))
  r.checkProp "preflight_maxTotalBytes_0"
    (failure malformed [(address 9, ⟨#[1]⟩)] (bounds := { limits with maxTotalBytes := 0 }) = some (.limit .totalBytes))
  r.checkProp "preflight_falseStore_maxRecords_2"
    (failure (encode falseStore) (bounds := { limits with maxRecords := 2 }) = some (.limit .records))
  r.check "preflight_all_zero_empty" <|
    (preflight
      { maxRecords := 0, maxBlobs := 0, maxTotalBytes := 0, maxRecordBytes := 0,
        maxRecordUnivNodes := 0 } [] []).isOk
  r.checkProp "preflight_two_blobs_maxBlobs_1"
    (failure [] [(address 9, ⟨#[]⟩), (address 10, ⟨#[]⟩)] (bounds := { limits with maxBlobs := 1 }) =
      some (.limit .blobs))
  r.check "entryAgrees_maxRecords_0" (entryAgrees malformed (bounds := { limits with maxRecords := 0 }))
  r.check "entryAgrees_maxBlobs_0"
    (entryAgrees malformed [(address 9, ⟨#[]⟩)] (bounds := { limits with maxBlobs := 0 }))
  r.check "entryAgrees_maxTotalBytes_0"
    (entryAgrees malformed [(address 9, ⟨#[1]⟩)] (bounds := { limits with maxTotalBytes := 0 }))
  r.check "entryAgrees_falseStore_maxRecords_2"
    (entryAgrees (encode falseStore) (bounds := { limits with maxRecords := 2 }))
  r.check "entryAgrees_two_blobs_maxBlobs_1"
    (entryAgrees [] [(address 9, ⟨#[]⟩), (address 10, ⟨#[]⟩)] (bounds := { limits with maxBlobs := 1 }))
  -- Key uniqueness
  r.checkProp "dup_twice" (failure twice = some (.duplicate .records 1 (address 1)))
  r.checkProp "dup_blobTwice"
    (failure (encode [(address 1, identity)]) blobTwice = some (.duplicate .blobs 1 (address 9)))
  r.checkProp "dup_malformed_payloads"
    (failure [(address 1, ⟨#[]⟩), (address 1, ⟨#[0xff]⟩)] = some (.duplicate .records 1 (address 1)))
  r.checkProp "dup_records_before_blobs" (failure twice blobTwice = some (.duplicate .records 1 (address 1)))
  r.checkProp "limit_before_dup"
    (failure twice (bounds := { limits with maxRecords := 1 }) = some (.limit .records))
  r.check "entryAgrees_twice" (entryAgrees twice)
  r.check "entryAgrees_blobTwice" (entryAgrees (encode [(address 1, identity)]) blobTwice)
  r.check "entryAgrees_dup_malformed" (entryAgrees [(address 1, ⟨#[]⟩), (address 1, ⟨#[0xff]⟩)])
  -- the same authentic record twice is a duplicate
  r.checkProp "dup_sealed_twice"
    (failure (sealed [(address 1, identity), (address 1, identity)]) =
      some (.duplicate .records 1 (fixtureHash (Ixon.serConstant identity))))
  -- controls: distinct keys pass the stage, and a record key may also be a blob key
  r.checkProp "distinct_keys_pass"
    (failure (sealed [(address 1, identity), (address 2, aliasIdentity)])
      [authentic ⟨#[1]⟩, authentic ⟨#[2]⟩] = none)
  r.check "record_key_as_blob_key_accepts"
    (accepts [(address 1, identity)] [(address 1, Ixon.serConstant identity)])
  r.check "record_key_as_blob_key_same_addr" <|
    (rekey fixtureHash [(address 1, identity)] [(address 1, Ixon.serConstant identity)]).encoded.map (·.1) ==
      (rekey fixtureHash [(address 1, identity)] [(address 1, Ixon.serConstant identity)]).blobs.map (·.1)
  r.check "uniqueKeys_empty" (uniqueKeys [] []).isOk
  -- Authentication
  r.checkProp "mismatch_record_0" (failure (encode [(address 1, identity)]) = some (.mismatch .records 0 (address 1)))
  r.checkProp "mismatch_record_1"
    (failure (sealed [(address 1, identity)] ++ encode [(address 2, aliasIdentity)]) =
      some (.mismatch .records 1 (address 2)))
  r.checkProp "mismatch_blob_1"
    (failure (sealed [(address 1, identity)]) [authentic ⟨#[1]⟩, (address 9, ⟨#[2]⟩)] =
      some (.mismatch .blobs 1 (address 9)))
  r.checkProp "mismatch_before_decode"
    (failure [(address 1, ⟨#[0xff]⟩)] = some (.mismatch .records 0 (address 1)))
  r.checkProp "mismatch_other_payload"
    (failure [(fixtureHash (Ixon.serConstant identity), Ixon.serConstant sharedIdentity)] =
      some (.mismatch .records 0 (fixtureHash (Ixon.serConstant identity))))
  r.checkProp "mismatch_appended_byte"
    (failure [(fixtureHash (Ixon.serConstant identity), (Ixon.serConstant identity).push 0)] =
      some (.mismatch .records 0 (fixtureHash (Ixon.serConstant identity))))
  r.check "entryAgrees_mismatch_record" (entryAgrees (encode [(address 1, identity)]))
  r.check "entryAgrees_mismatch_blob"
    (entryAgrees (sealed [(address 1, identity)]) [authentic ⟨#[1]⟩, (address 9, ⟨#[2]⟩)])
  r.check "mismatch_outcome_rejected" <|
    match check (encode [(address 1, identity)]) with
    | .error error => error.outcome == .rejected
    | .ok _ => false
  r.check "authenticate_empty" (authenticate fixtureHash [] []).isOk
  r.check "authenticate_falseStore" (authenticate fixtureHash (sealed falseStore) [authentic ⟨#[1]⟩]).isOk
  -- Exact byte and per-record limits
  r.checkProp "limit_totalBytes_two_minus_1"
    (failure two (bounds := { limits with maxTotalBytes := payloadBytes two - 1 }) = some (.limit .totalBytes))
  r.checkProp "limit_totalBytes_two_exact"
    (failure two (bounds := { limits with maxTotalBytes := payloadBytes two }) = none)
  r.checkProp "limit_totalBytes_one_blob_minus_1"
    (failure one blob (bounds := { limits with maxTotalBytes := payloadBytes one + payloadBytes blob - 1 }) =
      some (.limit .totalBytes))
  r.checkProp "limit_totalBytes_one_blob_exact"
    (failure one blob (bounds := { limits with maxTotalBytes := payloadBytes one + payloadBytes blob }) = none)
  r.checkProp "limit_recordBytes_minus_1"
    (failure one (bounds := { limits with maxRecordBytes := payloadBytes one - 1 }) = some (.limit .recordBytes))
  r.check "entryAgrees_recordBytes_minus_1"
    (entryAgrees one (bounds := { limits with maxRecordBytes := payloadBytes one - 1 }))
  r.checkProp "limit_recordBytes_exact"
    (failure one (bounds := { limits with maxRecordBytes := payloadBytes one }) = none)
  r.checkProp "limit_recordUnivNodes_0"
    (failure one (bounds := { limits with maxRecordUnivNodes := 0 }) = some (.limit .recordUnivNodes))
  r.check "entryAgrees_recordUnivNodes_0"
    (entryAgrees one (bounds := { limits with maxRecordUnivNodes := 0 }))
  r.checkProp "limit_recordUnivNodes_1"
    (failure one (bounds := { limits with maxRecordUnivNodes := 1 }) = none)
  r.check "check_two_exact_totalBytes"
    (check two (bounds := { limits with maxTotalBytes := payloadBytes two })).isOk
  r.check "check_one_blob_exact_totalBytes"
    (check one blob (bounds := { limits with maxTotalBytes := payloadBytes one + payloadBytes blob })).isOk
  r.check "entryAgrees_totalBytes_two_minus_1"
    (entryAgrees two (bounds := { limits with maxTotalBytes := payloadBytes two - 1 }))
  r.check "entryAgrees_totalBytes_one_blob_minus_1"
    (entryAgrees one blob (bounds := { limits with maxTotalBytes := payloadBytes one + payloadBytes blob - 1 }))
  -- Prefix, suffix, alternate spellings, and depth limit
  r.check "decodeFailure_all_prefixes" <|
    (List.range (Ixon.serConstant identity).size).all fun size =>
      decodeFailureOf [authentic ((Ixon.serConstant identity).extract 0 size)] 0
  r.check "decodeFailure_all_appended_bytes" <|
    (List.range 256).all fun byte =>
      decodeFailureOf [authentic ((Ixon.serConstant identity).push byte.toUInt8)] 0
  r.check "decodeFailure_alternateSpellings" <|
    alternateSpellings.all fun bytes =>
      decodeFailureOf [authentic bytes] 0
  r.check "decodeFailure_empty_second" (decodeFailureOf (one ++ [authentic ⟨#[]⟩]) 1)
  r.check "decodeFailure_invalidSharingCount" (decodeFailureOf (one ++ [authentic invalidSharingCount]) 1)
  r.check "decodeFailure_overflow_sharingCount" <|
    decodeFailureOf (one ++ [authentic (recordSharingCount [0xC3, 0x80, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])]) 1
  r.checkProp "limit_depth_successorBomb"
    (failure [authentic (recordUnivsPayload 1 successorBomb)] = some (.limit .depth))
  r.check "entryAgrees_depth_successorBomb"
    (entryAgrees [authentic (recordUnivsPayload 1 successorBomb)])
  -- Strict admission: universe-parameter bound
  r.check "admitLevels_1024_ok" (admitLevels [(address 1, axiomWith 1024), (address 2, identity)]).isOk
  r.check "admitLevels_1025_error" <|
    match admitLevels [(address 1, identity), (address 2, axiomWith 1025)] with
    | .error (.levels 1 a 1025) => a == address 2
    | _ => false
  r.check "admitLevels_max_declined" <|
    match admitLevels [(address 1, axiomWith 4294967295)] with
    | .error e => e.outcome == .declined
    | _ => false
  r.check "checkBytesStrict_200000_levels" <|
    match checkBytesStrict .committed fixtureHash binding limits
        (sealed [(address 1, axiomWith 200000)]) [] with
    | .error (.levels 0 _ 200000) => true
    | _ => false
  r.check "levelCount_ctor_member" <|
    levelCount falseBlock.info == 1 &&
      levelCount (.muts #[.indc ⟨false, 0, 0, 0, .sort 0,
        #[{ isUnsafe := false, lvls := 2000, cidx := 0, params := 0, fields := 0, typ := .sort 0 }]⟩]) ==
        2000
  r.check "checkBytesStrict_falseStore_ok"
    (checkBytesStrict .committed fixtureHash binding limits (sealed falseStore) []).isOk
  -- Strict admission: pinned roles
  r.check "admitPinnedRoles_defaultTable" <|
    match Ix.Kernel.Reader.defaultTable with
    | .ok d => (admitPinnedRoles .committed d).isOk
    | .error _ => false
  r.check "strictOn_committed_id" <|
    match strictOn .committed id with
    | some (.ok _) => true
    | _ => false
  r.check "strictOn_committed_rebind_stringOfList" <|
    match strictOn .committed (rebind · .stringOfList (address 7)) with
    | some (.error (.unpinned .stringOfList (some a) (some _))) => a == address 7
    | _ => false
  r.check "strictOn_asBound_rebind_stringOfList" <|
    match strictOn .asBound (rebind · .stringOfList (address 7)) with
    | some (.ok _) => true
    | _ => false
  r.check "strictOn_committed_all_pinnedToReference" <|
    Ix.Kernel.Role.pinnedToReference.all fun r =>
      match strictOn .committed (rebind · r (address 7)) with
      | some (.error (.unpinned r' _ _)) => r' == r
      | _ => false
  r.check "strictOn_committed_rebind_true_declined" <|
    match strictOn .committed (rebind · .true (address 7)) with
    | some (.error e) => e.outcome == .declined
    | _ => false
  r.check "strictOn_trustAnchors_allows_literalSupport" <|
    Ix.Kernel.Role.literalSupportPinned.all fun r =>
      match strictOn .trustAnchors (rebind · r (address 7)) with
      | some (.ok _) => true
      | _ => false
  r.check "strictOn_trustAnchors_pins_trustAnchorsPinned" <|
    Ix.Kernel.Role.trustAnchorsPinned.all fun r =>
      match strictOn .trustAnchors (rebind · r (address 7)) with
      | some (.error (.unpinned r' _ _)) => r' == r
      | _ => false
  r.check "admitPinnedRoles_unpinned_bool_ok" <|
    match Ix.Kernel.Reader.defaultTable with
    | .ok d => (admitPinnedRoles .committed (rebind d .bool (address 7))).isOk
    | .error _ => false
  r.check "admitPinnedRoles_unbound_stringOfList_ok" <|
    match Ix.Kernel.Reader.defaultTable with
    | .ok d => (admitPinnedRoles .committed
        { d with bound := d.bound.filter fun (s, _) => s != .stringOfList }).isOk
    | .error _ => false
  -- Natural literal reading matches Horner's rule
  r.check "natural_horner_agreement" <|
    [0, 1, 64, 65, 129, 1000].all fun n =>
      let bytes : ByteArray := ⟨(Array.range n).map fun i => (i * 7 + 3).toUInt8⟩
      Ix.Kernel.Reader.natural bytes == bytes.data.foldr (fun byte rest => byte.toNat + 256 * rest) 0
  -- Géran fallback within budget
  r.check "geran_isEquiv_4" (Ix.Kernel.Level.isEquiv (.succ (.param 0)) (.succ (geranMax 4)) == some false)
  r.check "geran_isEquiv_24" (Ix.Kernel.Level.isEquiv (.succ (.param 0)) (.succ (geranMax 24)) == some false)
  r.check "geran_isEquiv_64" (Ix.Kernel.Level.isEquiv (.succ (.param 0)) (.succ (geranMax 64)) == some false)
  r.check "geran_sizeBound_500"
    (Ix.Kernel.Level.Geran.sizeBound (geranChain 500) == Ix.Kernel.Level.Geran.budget + 1)
  r.check "geran_not_withinBudget_500" (!Ix.Kernel.Level.Geran.withinBudget (.param 0) (geranMax 500))
  r.check "geran_cost_500_none" (Ix.Kernel.Level.geranCost 4096 (.param 0) (geranMax 500) == none)
  r.check "geran_withinBudget_subtypeLevel" (Ix.Kernel.Level.Geran.withinBudget (.param 1) subtypeLevel)
  r.check "geran_isEquiv_subtypeLevel_eqLevel" (Ix.Kernel.Level.isEquiv subtypeLevel eqLevel == some true)
  r.finish

end Tests.Ix.Kernel.ByteAdmission
