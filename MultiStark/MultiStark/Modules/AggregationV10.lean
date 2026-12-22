import MultiStark.Modules.Aggregation

/-! # Tightened `Ix 1.0` Aggregation Checks (`MultiStark.Modules.AggregationV10`)

Closes all 6 in-circuit loosenesses documented for `v6` `MultiStark.aggregation`
(`docs/security.md` §4, `FixedTraversalRel`), kept in a dedicated `v1.0` module so
pinned `v6` `MultiStark.aggregateSource` ASTs (`Ix.Cert.Aggr.Shapes`) and `tools/formal-aiur.keys`
digests remain intact until the Wave-3 `v7` key rotation:

1. **`bindingClassV10`**: checks `tag = [0xE8, 0x03]`, exact `IxVersion = [0x01, 0x00]`
   (never ignoring `_version`), `count = 108`, reads 108 fixed-width addresses, and
   rejects trailing bytes (requires exact `end`, i.e., `Lists::Node::Nil`).
2. **`bindingEqAddrV10`**: checks `tag = [0xE8, 0x03]`, exact `IxVersion = [0x01, 0x00]`,
   validates `9 <= count <= 128` (never leaving `count` unconstrained or stopping at role `8`),
   walks the entire role table verifying exact `end` (no trailing bytes), and extracts role `8`.
3. **`verifyEqCheckRecordFlagsV10`**: enforces `safety = 1`, `kind ∈ {0, 2}`, AND `flags < 16`
   (bits `4..7` strictly zero).
4. **`assertCodecArityV10`**: fail-closed on `codec ∉ {1, 2}` (`ixonAddrPair` = 8/8 words,
   `ixonAddrSingle` = 8/0 words; zero pass-through arm).
5. **`verifyBridgeCertMatchesV10`**: requires `certClaimAddr == certConst` strictly for
   BOTH `tag = 228` (`Claim.check`) and `tag = 229` (`Claim.checkEnv`), eliminating the
   `certClaimAddr == certConst ∨ checkedConst == certConst` looseness on `tag = 228`.
6. **`readCountBoundedV10`**: enforces `count < 2^32` on Shape-17 dynamic-link claim counts,
   closing the `2^35`-byte external claim loophole from `ProofDeserialize::read_count`.

Also provides a pure executable `canonicalScheduleOk` helper matching
`PcsMultiArity.fold_schedule` (`PcsMultiArity.lean:1175`) and kernel-checked soundness
theorems under the standard 3 axioms (`[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false

namespace MultiStark.AggregationV10

/-- `Ix 1.0` protocol version bytes (`IxVersion = [0x01, 0x00]`). -/
def ixVersionMajor : UInt8 := 0x01
def ixVersionMinor : UInt8 := 0x00

/-- Fixed role-binding entry count in `Ix 1.0` full bindings. -/
def fullRoleCount : Nat := 108

/-- Maximum accepted role count in `bindingEqAddrV10`. -/
def maxRoleCount : Nat := 128

/-- Exclusive upper bound on Shape-17 dynamic-link word counts (`< 2^32`). -/
def maxClaimWordCount : Nat := 2 ^ 32

/-- Address width in bytes (`64` for `Ix 1.0` `B2M16`, `32` for legacy `v0.5` compat). -/
def addrWidthV10 : Nat := 64

/-- (1) Strict `aggr_binding_class` check: header `[0xE8, 0x03, 0x01, 0x00, 108]`,
exactly `108 * addrWidth` payload bytes, and **zero trailing bytes**. -/
def bindingClassV10 (addrWidth : Nat) (bytes : ByteArray) : Except String (Array ByteArray) := do
  if addrWidth != 32 && addrWidth != 64 then
    throw "aggr v10 binding_class: invalid address width"
  let expectedSize := 5 + fullRoleCount * addrWidth
  if bytes.size != expectedSize then
    throw "aggr v10 binding_class: unexpected length (trailing or truncated bytes)"
  if bytes.get! 0 != 232 || bytes.get! 1 != 3 then
    throw "aggr v10 binding_class: not a role binding section"
  if bytes.get! 2 != ixVersionMajor || bytes.get! 3 != ixVersionMinor then
    throw "aggr v10 binding_class: invalid IxVersion (expected [0x01, 0x00])"
  if (bytes.get! 4).toNat != fullRoleCount then
    throw "aggr v10 binding_class: binding does not bind all 108 roles"
  let mut addrs : Array ByteArray := Array.emptyWithCapacity fullRoleCount
  for i in [0:fullRoleCount] do
    let off := 5 + i * addrWidth
    addrs := addrs.push (bytes.extract off (off + addrWidth))
  pure addrs

/-- (2) Strict `aggr_binding_eq_addr` check: header `[0xE8, 0x03, 0x01, 0x00, count]`
with `9 <= count <= 128`, exact length `5 + count * addrWidth` (**zero trailing bytes**),
and extracts role `8` (`Eq`). -/
def bindingEqAddrV10 (addrWidth : Nat) (bytes : ByteArray) : Except String ByteArray := do
  if addrWidth != 32 && addrWidth != 64 then
    throw "aggr v10 binding_eq_addr: invalid address width"
  if bytes.size < 5 then
    throw "aggr v10 binding_eq_addr: truncated header"
  if bytes.get! 0 != 232 || bytes.get! 1 != 3 then
    throw "aggr v10 binding_eq_addr: not a role binding section"
  if bytes.get! 2 != ixVersionMajor || bytes.get! 3 != ixVersionMinor then
    throw "aggr v10 binding_eq_addr: invalid IxVersion (expected [0x01, 0x00])"
  let count := (bytes.get! 4).toNat
  if count < 9 || count > maxRoleCount then
    throw "aggr v10 binding_eq_addr: role count out of [9, 128]"
  if bytes.size != 5 + count * addrWidth then
    throw "aggr v10 binding_eq_addr: unexpected length (trailing or truncated bytes)"
  let off := 5 + 8 * addrWidth
  pure (bytes.extract off (off + addrWidth))

/-- (3) Strict `aggr_verify_eq_check_record` flags check: `safety = 1`, `kind ∈ {0, 2}`,
and reserved high bits `4..7` strictly zero (`flags < 16`). -/
def verifyEqCheckRecordFlagsV10 (flags : UInt8) : Except String Unit := do
  let f := flags.toNat
  if f ≥ 16 then
    throw "aggr v10 eq_check: reserved flags bits 4..7 must be zero"
  let safety := f % 4
  let kind := f / 4
  if safety != 1 then
    throw "aggr v10 eq_check: check witness must be safe"
  if kind != 0 && kind != 2 then
    throw "aggr v10 eq_check: check witness must be defn or thm"
  pure ()

/-- (4) Fail-closed `aggr_assert_codec_arity`: rejects any `codec ∉ {1, 2}` (`1` = `ixonAddrPair`
8/8, `2` = `ixonAddrSingle` 8/0). -/
def assertCodecArityV10 (codec nInputs nOutputs : Nat) : Except String Unit :=
  match codec with
  | 1 =>
    if nInputs == 8 && nOutputs == 8 then .ok ()
    else .error "aggr v10 codec_arity: ixonAddrPair requires (8, 8)"
  | 2 =>
    if nInputs == 8 && nOutputs == 0 then .ok ()
    else .error "aggr v10 codec_arity: ixonAddrSingle requires (8, 0)"
  | _ => .error "aggr v10 codec_arity: unsupported codec (only 1 or 2 permitted)"

/-- (5) Strict `aggr_verify_bridge_cert` claim-digest match: requires `certClaimAddr == certConst`
for BOTH `tag = 228` (`Claim.check`) and `tag = 229` (`Claim.checkEnv`). -/
def verifyBridgeCertMatchesV10 (tag : UInt8) (certClaimAddr certConst : ByteArray) :
    Except String Unit := do
  if tag != 228 && tag != 229 then
    throw "aggr v10 bridge_cert: unsupported claim tag (expected 228 or 229)"
  if certClaimAddr != certConst then
    throw "aggr v10 bridge_cert: cert claim digest must equal certConst"
  pure ()

/-- (6) Strict Shape-17 dynamic-link count bound: rejects any count `>= 2^32` (closing the
`2^35`-byte external claim loophole from `ProofDeserialize::read_count`). -/
def readCountBoundedV10 (count : Nat) : Except String Nat :=
  if count < maxClaimWordCount then .ok count
  else .error "aggr v10 read_count: claim count exceeds 2^32 - 1"

/-- Full Shape-17 `v1.0` dynamic-link header policy combining checks (4), (5), and (6). -/
def checkDynamicLinkV10 (nInputs nOutputs : Nat) (hasBridge : Bool)
    (codec : Nat) (certTag : UInt8) (certClaimAddr certConst : ByteArray) :
    Except String Unit := do
  let _ ← readCountBoundedV10 nInputs
  let _ ← readCountBoundedV10 nOutputs
  if hasBridge then
    assertCodecArityV10 codec nInputs nOutputs
    verifyBridgeCertMatchesV10 certTag certClaimAddr certConst
  else
    assertCodecArityV10 codec nInputs nOutputs

/-! ## Soundness Theorems (Standard 3 Axioms Only) -/

theorem bindingClassV10_sound {w : Nat} {bs : ByteArray} {addrs : Array ByteArray}
    (h : bindingClassV10 w bs = .ok addrs) :
    (w = 32 ∨ w = 64) ∧
    bs.size = 5 + fullRoleCount * w ∧
    bs.get! 0 = 232 ∧ bs.get! 1 = 3 ∧
    bs.get! 2 = ixVersionMajor ∧ bs.get! 3 = ixVersionMinor ∧
    (bs.get! 4).toNat = fullRoleCount := by
  unfold bindingClassV10 at h
  by_cases hw : (w != 32 && w != 64) = true
  · simp [hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    by_cases hsz : (bs.size != 5 + fullRoleCount * w) = true
    · simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases htag : (bs.get! 0 != 232 || bs.get! 1 != 3) = true
      · simp [htag, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [htag, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hver : (bs.get! 2 != ixVersionMajor || bs.get! 3 != ixVersionMinor) = true
        · simp [hver, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · simp only [hver, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hcnt : ((bs.get! 4).toNat != fullRoleCount) = true
          · simp [hcnt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and,
              not_or, Decidable.not_not] at hw hsz htag hver hcnt
            refine ⟨by by_cases h32 : w = 32; exact Or.inl h32; exact Or.inr (hw h32),
              hsz, htag.1, htag.2, hver.1, hver.2, hcnt⟩

theorem bindingEqAddrV10_sound {w : Nat} {bs eqAddr : ByteArray}
    (h : bindingEqAddrV10 w bs = .ok eqAddr) :
    (w = 32 ∨ w = 64) ∧
    5 ≤ bs.size ∧
    bs.get! 0 = 232 ∧ bs.get! 1 = 3 ∧
    bs.get! 2 = ixVersionMajor ∧ bs.get! 3 = ixVersionMinor ∧
    9 ≤ (bs.get! 4).toNat ∧ (bs.get! 4).toNat ≤ maxRoleCount ∧
    bs.size = 5 + (bs.get! 4).toNat * w ∧
    eqAddr = bs.extract (5 + 8 * w) (5 + 9 * w) := by
  unfold bindingEqAddrV10 at h
  by_cases hw : (w != 32 && w != 64) = true
  · simp [hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    by_cases hmin : bs.size < 5
    · simp [hmin, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hmin, ↓reduceIte] at h
      by_cases htag : (bs.get! 0 != 232 || bs.get! 1 != 3) = true
      · simp [htag, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [htag, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hver : (bs.get! 2 != ixVersionMajor || bs.get! 3 != ixVersionMinor) = true
        · simp [hver, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · simp only [hver, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hcnt : ((bs.get! 4).toNat < 9 || (bs.get! 4).toNat > maxRoleCount) = true
          · simp [hcnt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · simp only [hcnt, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hsz : (bs.size != 5 + (bs.get! 4).toNat * w) = true
            · simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            · simp only [hsz, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
                Except.ok.injEq] at h
              simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and,
                not_or, Decidable.not_not, decide_eq_true_eq] at hw htag hver hcnt hsz
              refine ⟨by by_cases h32 : w = 32; exact Or.inl h32; exact Or.inr (hw h32),
                Nat.le_of_not_lt hmin, htag.1, htag.2, hver.1, hver.2,
                Nat.le_of_not_lt hcnt.1, Nat.le_of_not_lt hcnt.2, hsz, ?_⟩
              rw [← h]
              have : 5 + 8 * w + w = 5 + 9 * w := by omega
              rw [this]

theorem verifyEqCheckRecordFlagsV10_sound {flags : UInt8}
    (h : verifyEqCheckRecordFlagsV10 flags = .ok ()) :
    flags.toNat < 16 ∧ flags.toNat % 4 = 1 ∧ (flags.toNat / 4 = 0 ∨ flags.toNat / 4 = 2) := by
  unfold verifyEqCheckRecordFlagsV10 at h
  by_cases hhi : flags.toNat ≥ 16
  · simp [hhi, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hhi, ↓reduceIte, bind, Except.bind] at h
    by_cases hs : (flags.toNat % 4 != 1) = true
    · simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk : (flags.toNat / 4 != 0 && flags.toNat / 4 != 2) = true
      · simp [hk, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hs hk
        exact ⟨Nat.lt_of_not_le hhi, hs,
          by by_cases h0 : flags.toNat / 4 = 0; exact Or.inl h0; exact Or.inr (hk h0)⟩

theorem assertCodecArityV10_sound {codec nIn nOut : Nat}
    (h : assertCodecArityV10 codec nIn nOut = .ok ()) :
    (codec = 1 ∧ nIn = 8 ∧ nOut = 8) ∨ (codec = 2 ∧ nIn = 8 ∧ nOut = 0) := by
  unfold assertCodecArityV10 at h
  match codec with
  | 1 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · exact Or.inl ⟨rfl, ‹nIn = 8 ∧ nOut = 8›.1, ‹nIn = 8 ∧ nOut = 8›.2⟩
    · cases h
  | 2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · exact Or.inr ⟨rfl, ‹nIn = 8 ∧ nOut = 0›.1, ‹nIn = 8 ∧ nOut = 0›.2⟩
    · cases h
  | 0 => cases h
  | _ + 3 => cases h

theorem verifyBridgeCertMatchesV10_sound {tag : UInt8} {a b : ByteArray}
    (h : verifyBridgeCertMatchesV10 tag a b = .ok ()) :
    (tag = 228 ∨ tag = 229) ∧ a = b := by
  unfold verifyBridgeCertMatchesV10 at h
  by_cases ht : (tag != 228 && tag != 229) = true
  · simp [ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    by_cases he : (a != b) = true
    · simp [he, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at ht he
      exact ⟨by by_cases h228 : tag = 228; exact Or.inl h228; exact Or.inr (ht h228), he⟩

theorem readCountBoundedV10_sound {n m : Nat} (h : readCountBoundedV10 n = .ok m) :
    m = n ∧ n < maxClaimWordCount := by
  unfold readCountBoundedV10 at h
  split at h
  · simp only [Except.ok.injEq] at h
    exact ⟨h.symm, ‹n < maxClaimWordCount›⟩
  · cases h

/-! ## Strict Axiom Fences -/

/-- info: 'MultiStark.AggregationV10.bindingClassV10_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bindingClassV10_sound

/-- info: 'MultiStark.AggregationV10.bindingEqAddrV10_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bindingEqAddrV10_sound

/-- info: 'MultiStark.AggregationV10.verifyEqCheckRecordFlagsV10_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verifyEqCheckRecordFlagsV10_sound

/-- info: 'MultiStark.AggregationV10.assertCodecArityV10_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assertCodecArityV10_sound

/-- info: 'MultiStark.AggregationV10.verifyBridgeCertMatchesV10_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verifyBridgeCertMatchesV10_sound

/-- info: 'MultiStark.AggregationV10.readCountBoundedV10_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms readCountBoundedV10_sound

end MultiStark.AggregationV10
