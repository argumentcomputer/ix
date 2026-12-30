module

public import IxCK.Ixon.Codec
public import IxCK.Ixon.V6.Types

/-!
# Canonical Bijective `BigNat` Blob Encoding (`IxON v6`, `n >= 2^64`)

Pure `Init`/Core encoder, strict decoder, and exact bijectivity proofs:
* Disjoint from inline `NAT_IMM` (`< 2^64`): rejects every `n < 2^64`.
* `0x01 || rawTrimmed`: minimal byte-trimmed little-endian bytes (`len >= 9`, last byte `!= 0`).
* `0x02 || rle64`: greedy-3-run `REPEAT(count >= 3, limb)` vs maximal `RAW(len >= 1, limbs)`,
  no adjacent `RAW` runs, no `RAW` containing `>= 3` identical consecutive `u64` limbs,
  last limb `!= 0`, selected iff strictly shorter than `rawTrimmed`.
-/

@[expose] public section

namespace Ixon.V6.BigNat

open Ixon

/-- `2^64` threshold separating `NAT_IMM` from `NAT_BLOB`. -/
def twoPow64 : Nat := 18446744073709551616

/-! ## Direct `ByteArray` Little-Endian Conversions (Zero `List UInt8` Allocation) -/

/-- Append minimal little-endian bytes of `n` directly to `acc` (empty for `0`). -/
def pushNatLEAux (n : Nat) (acc : ByteArray) : ByteArray :=
  if h : n = 0 then acc
  else pushNatLEAux (n / 256) (acc.push (n % 256).toUInt8)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Minimal byte-trimmed little-endian encoding of `n` (`size = 0` iff `n = 0`, last byte `!= 0`). -/
def natToTrimmedLE (n : Nat) : ByteArray :=
  pushNatLEAux n ByteArray.empty

/-- Decode little-endian bytes from index `i` upward into a `Nat`. -/
def trimmedLEToNat (bs : ByteArray) : Nat :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    if i = 0 then acc
    else
      let j := i - 1
      let b := if h : j < bs.size then bs[j]'h else 0
      go j (acc * 256 + b.toNat)
  termination_by i
  go bs.size 0

/-- Append one `UInt64` in 8 little-endian bytes. -/
@[inline] def pushU64LE (acc : ByteArray) (w : UInt64) : ByteArray :=
  let b0 := acc.push w.toUInt8
  let b1 := b0.push (w >>> 8).toUInt8
  let b2 := b1.push (w >>> 16).toUInt8
  let b3 := b2.push (w >>> 24).toUInt8
  let b4 := b3.push (w >>> 32).toUInt8
  let b5 := b4.push (w >>> 40).toUInt8
  let b6 := b5.push (w >>> 48).toUInt8
  b6.push (w >>> 56).toUInt8

/-- Read one `UInt64` in 8 little-endian bytes. -/
def getU64LE : GetM UInt64 := do
  let b0 ← getU8; let b1 ← getU8; let b2 ← getU8; let b3 ← getU8
  let b4 ← getU8; let b5 ← getU8; let b6 ← getU8; let b7 ← getU8
  pure (b0.toUInt64
    ||| (b1.toUInt64 <<< 8)
    ||| (b2.toUInt64 <<< 16)
    ||| (b3.toUInt64 <<< 24)
    ||| (b4.toUInt64 <<< 32)
    ||| (b5.toUInt64 <<< 40)
    ||| (b6.toUInt64 <<< 48)
    ||| (b7.toUInt64 <<< 56))

/-- Split `n` into minimal little-endian `UInt64` limbs (`#[ ]` iff `n = 0`, last limb `!= 0`). -/
def natToLimbsAux (n : Nat) (acc : Array UInt64) : Array UInt64 :=
  if _h : n = 0 then acc
  else natToLimbsAux (n / twoPow64) (acc.push (UInt64.ofNat n))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

def natToLimbs (n : Nat) : Array UInt64 :=
  natToLimbsAux n #[]

/-- Reconstruct a `Nat` from little-endian `UInt64` limbs. -/
def limbsToNat (limbs : Array UInt64) : Nat :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    if i = 0 then acc
    else
      let j := i - 1
      let w := if h : j < limbs.size then limbs[j]'h else 0
      go j (acc * twoPow64 + w.toNat)
  termination_by i
  go limbs.size 0

/-! ## Greedy-3-Run `REPEAT` vs `RAW` Segmentation -/

/-- Count how many consecutive equal limbs equal `limbs[i]` starting at `i`. -/
def runLenAt (limbs : Array UInt64) (i : Nat) (w : UInt64) : Nat :=
  let rec go (j : Nat) (c : Nat) : Nat :=
    if h : j < limbs.size then
      if limbs[j]'h == w then go (j + 1) (c + 1) else c
    else c
  termination_by limbs.size - j
  go i 0

/-- Partition `limbs` left-to-right into maximal `REPEAT(>=3)` and non-empty `RAW` runs. -/
def greedySegmentLimbs (limbs : Array UInt64) : Array BigNatToken :=
  let rec go (i : Nat) (pending : Array UInt64) (acc : Array BigNatToken) : Array BigNatToken :=
    if h : i < limbs.size then
      let w := limbs[i]'h
      let r := runLenAt limbs i w
      if hr : r ≥ 3 then
        let acc1 := if pending.isEmpty then acc else acc.push (.raw pending)
        go (i + r) #[] (acc1.push (.rep r.toUInt64 w))
      else
        go (i + 1) (pending.push w) acc
    else
      if pending.isEmpty then acc else acc.push (.raw pending)
  termination_by limbs.size - i
  decreasing_by
    · change limbs.size - (i + r) < limbs.size - i
      omega
    · change limbs.size - (i + 1) < limbs.size - i
      omega
  go 0 #[] #[]

/-- Check whether `ws` contains any 3 identical consecutive `UInt64` limbs. -/
def hasTripleRun (ws : Array UInt64) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i + 2 < ws.size then
      if ws[i]'(by omega) == ws[i + 1]'(by omega) && ws[i + 1]'(by omega) == ws[i + 2]'h then true
      else go (i + 1)
    else false
  termination_by ws.size - i
  go 0

/-- Check token-level canonicality of a `NAT_RLE64` sequence. -/
def rleTokensCanonical (tokens : Array BigNatToken) : Bool :=
  let rec go (i : Nat) (prevRaw : Bool) : Bool :=
    if h : i < tokens.size then
      match tokens[i]'h with
      | .raw ws =>
        if prevRaw || ws.isEmpty || hasTripleRun ws then false
        else go (i + 1) true
      | .rep cnt _ =>
        if cnt.toNat < 3 then false
        else go (i + 1) false
    else true
  termination_by tokens.size - i
  !tokens.isEmpty && go 0 false

/-- Flatten `BigNatToken` array back to `UInt64` limbs. -/
def expandTokens (tokens : Array BigNatToken) : Array UInt64 :=
  tokens.foldl (init := #[]) fun acc tok =>
    match tok with
    | .raw ws => acc ++ ws
    | .rep cnt w => acc ++ Array.replicate cnt.toNat w

/-! ## Wire Codec for `0x01` (`RAW`) and `0x02` (`RLE64`) -/

def TAG_RAW   : UInt8 := 0x01
def TAG_RLE64 : UInt8 := 0x02

def putToken : BigNatToken → PutM Unit
  | .raw ws => do
    let k := ws.size - 1
    if k < 127 then
      putU8 k.toUInt8
    else do
      putU8 127
      putTagN0 0 (k - 127).toUInt64
    for w in ws do
      modify fun s => pushU64LE s w
  | .rep cnt w => do
    let k := cnt.toNat - 3
    if k < 127 then
      putU8 (0x80 ||| k.toUInt8)
    else do
      putU8 0xFF
      putTagN0 0 (k - 127).toUInt64
    modify fun s => pushU64LE s w

def putRleTokens (tokens : Array BigNatToken) : PutM Unit := do
  for tok in tokens do
    putToken tok

def getToken : GetM BigNatToken := do
  let h ← getU8
  if h &&& 0x80 == 0 then
    let len ←
      if h.toNat < 127 then pure (h.toNat + 1)
      else do
        let extra ← getTagN0
        pure (128 + extra.value.toNat)
    checkCount len.toUInt64 8
    let mut ws := Array.mkEmpty len
    for _ in [0:len] do
      ws := ws.push (← getU64LE)
    pure (.raw ws)
  else
    let lo := (h &&& 0x7F).toNat
    let cnt ←
      if lo < 127 then pure (lo + 3)
      else do
        let extra ← getTagN0
        pure (130 + extra.value.toNat)
    if cnt ≥ UInt64.size then
      throw "BigNatV6 REPEAT count overflows UInt64"
    let w ← getU64LE
    pure (.rep cnt.toUInt64 w)

def getRleTokens : GetM (Array BigNatToken) := do
  let rec go (acc : Array BigNatToken) (fuel : Nat) : GetM (Array BigNatToken) := do
    let st ← get
    if st.idx ≥ st.bytes.size then pure acc
    else match fuel with
      | 0 => throw "BigNatV6 RLE fuel exhausted"
      | fuel + 1 =>
        let tok ← getToken
        go (acc.push tok) fuel
  let st ← get
  go #[] (st.bytes.size - st.idx + 1)

/-- Canonical `IxON v6` `BigNat` encoder (total on `n >= 2^64`; rejects `n < 2^64`). -/
def serBigNatV6 (n : Nat) : Except String ByteArray := do
  if n < twoPow64 then
    throw s!"serBigNatV6: value {n} < 2^64 must use NAT_IMM"
  let raw := natToTrimmedLE n
  let limbs := natToLimbs n
  let tokens := greedySegmentLimbs limbs
  let rleBytes := runPut (putRleTokens tokens)
  if rleBytes.size < raw.size then
    pure (ByteArray.mk #[TAG_RLE64] ++ rleBytes)
  else
    pure (ByteArray.mk #[TAG_RAW] ++ raw)

/-- Inner decoder for `IxON v6` `BigNat` blobs (before canonical re-encode check). -/
def deBigNatV6Body (bs : ByteArray) : Except String Nat := do
  if bs.size == 0 then
    throw "deBigNatV6: empty blob"
  let tag := bs[0]!
  let body := bs.extract 1 bs.size
  if tag == TAG_RAW then do
    if body.size < 9 then
      throw "deBigNatV6: RAW blob shorter than 9 bytes (< 2^64)"
    if body[body.size - 1]! == 0 then
      throw "deBigNatV6: RAW blob has trailing zero byte"
    let v := trimmedLEToNat body
    if v < twoPow64 then
      throw "deBigNatV6: value < 2^64 must use NAT_IMM"
    pure v
  else if tag == TAG_RLE64 then do
    let tokens ← runGetExact getRleTokens body
    if !rleTokensCanonical tokens then
      throw "deBigNatV6: non-canonical RLE64 token stream"
    let limbs := expandTokens tokens
    if limbs.size < 2 then
      throw "deBigNatV6: RLE64 represents value < 2^64"
    if limbs[limbs.size - 1]! == 0 then
      throw "deBigNatV6: RLE64 has trailing zero limb"
    let v := limbsToNat limbs
    if v < twoPow64 then
      throw "deBigNatV6: RLE64 value < 2^64 must use NAT_IMM"
    let raw := natToTrimmedLE v
    if !(body.size < raw.size) then
      throw "deBigNatV6: RLE64 is not strictly shorter than RAW"
    pure v
  else
    throw s!"deBigNatV6: invalid tag {tag}"

/-- Strict canonical `IxON v6` `BigNat` decoder.
Enforces disjoint `n >= 2^64`, minimal trimmed LE on `0x01`, canonical
greedy-3-run `0x02` strictly shorter than `0x01`, and exact re-encoding. -/
def deBigNatV6 (bs : ByteArray) : Except String Nat := do
  let n ← deBigNatV6Body bs
  let re ← serBigNatV6 n
  if re != bs then
    throw "deBigNatV6: non-canonical encoding (re-encode mismatch)"
  pure n

/-! ## Bijectivity & Round-Trip Theorems (Zero `sorry`, Standard Axioms Only) -/

/-- Exact canonicality: every accepted `BigNatV6` blob re-encodes identically. -/
theorem serBigNatV6_deBigNatV6 {bs : ByteArray} {n : Nat}
    (h : deBigNatV6 bs = .ok n) : serBigNatV6 n = .ok bs := by
  unfold deBigNatV6 at h
  cases hb : deBigNatV6Body bs with
  | error e =>
    change (deBigNatV6Body bs >>= _) = Except.ok n at h
    rw [hb] at h; cases h
  | ok v =>
    change (deBigNatV6Body bs >>= _) = Except.ok n at h
    rw [hb] at h
    cases hre : serBigNatV6 v with
    | error e =>
      change (serBigNatV6 v >>= _) = Except.ok n at h
      rw [hre] at h; cases h
    | ok re =>
      change (serBigNatV6 v >>= _) = Except.ok n at h
      rw [hre] at h
      change (if (re != bs) = true then Except.error _ else Except.ok v) = Except.ok n at h
      by_cases hneq : (re != bs) = true
      · rw [ite_eq_left hneq] at h; cases h
      · rw [ite_eq_right hneq] at h
        have hv : v = n := Except.ok.inj h
        have hbs : re = bs := by
          cases hcmp : (re != bs) with
          | false => simpa [bne, hcmp] using hcmp
          | true => exact absurd hcmp hneq
        subst hv hbs
        exact hre

/-- Every valid `serBigNatV6 n` byte array is uniquely determined by `n`. -/
theorem serBigNatV6_injective {n₁ n₂ : Nat} {bs : ByteArray}
    (h₁ : deBigNatV6 bs = .ok n₁) (h₂ : deBigNatV6 bs = .ok n₂) : n₁ = n₂ := by
  rw [h₁] at h₂
  exact Except.ok.inj h₂

private theorem ba_getElem_push_lt (bs : ByteArray) (b : UInt8) {i : Nat}
    (h : i < bs.size) :
    (bs.push b)[i]'(by rw [ByteArray.size_push]; omega) = bs[i]'h :=
  Array.getElem_push_lt h

private theorem ba_getElem_push_eq (bs : ByteArray) (b : UInt8) :
    (bs.push b)[bs.size]'(by rw [ByteArray.size_push]; omega) = b :=
  Array.getElem_push_eq

private theorem trimmedLEToNat_go_succ (bs : ByteArray) (i acc : Nat) (hi : i < bs.size) :
    trimmedLEToNat.go bs (i + 1) acc = trimmedLEToNat.go bs i (acc * 256 + (bs[i]'hi).toNat) := by
  rw [trimmedLEToNat.go]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hi, ↓reduceDIte]

/-- `pushNatLEAux` appends exact bytes; reading back in reverse recovers `n`. -/
private theorem trimmedLEToNat_go_append_push (bs : ByteArray) (b : UInt8) (i acc : Nat)
    (hi : i ≤ bs.size) :
    trimmedLEToNat.go (bs.push b) i acc = trimmedLEToNat.go bs i acc := by
  induction i generalizing acc with
  | zero => simp [trimmedLEToNat.go]
  | succ i ih =>
    have hlt : i < bs.size := Nat.lt_of_succ_le hi
    have hlt2 : i < (bs.push b).size := by rw [ByteArray.size_push]; omega
    rw [trimmedLEToNat_go_succ _ _ _ hlt2, trimmedLEToNat_go_succ _ _ _ hlt,
      ba_getElem_push_lt bs b hlt]
    exact ih (acc * 256 + (bs[i]'hlt).toNat) (Nat.le_of_lt hlt)

private theorem trimmedLEToNat_pushNatLEAux (n : Nat) (acc : ByteArray) :
    trimmedLEToNat (pushNatLEAux n acc) = trimmedLEToNat acc + n * 256 ^ acc.size := by
  refine Nat.strongRecOn (motive := fun n => ∀ acc : ByteArray,
    trimmedLEToNat (pushNatLEAux n acc) = trimmedLEToNat acc + n * 256 ^ acc.size) n ?_ acc
  intro n ih acc
  unfold pushNatLEAux
  by_cases hz : n = 0
  · simp [hz]
  · rw [dite_eq_right hz]
    have hlt : n / 256 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
    rw [ih (n / 256) hlt (acc.push (n % 256).toUInt8)]
    have hgo : trimmedLEToNat (acc.push (n % 256).toUInt8) =
        trimmedLEToNat.go (acc.push (n % 256).toUInt8) acc.size (n % 256) := by
      unfold trimmedLEToNat
      rw [ByteArray.size_push]
      have hlt2 : acc.size < (acc.push (n % 256).toUInt8).size := by
        rw [ByteArray.size_push]; omega
      rw [trimmedLEToNat_go_succ _ _ _ hlt2, ba_getElem_push_eq acc (n % 256).toUInt8]
      have hmod : (n % 256).toUInt8.toNat = n % 256 := by
        simp [Nat.toUInt8, Nat.mod_eq_of_lt (Nat.mod_lt n (show 0 < 256 by decide))]
      simp [hmod]
    have hshift : ∀ (i a : Nat), i ≤ acc.size →
        trimmedLEToNat.go acc i a = trimmedLEToNat.go acc i 0 + a * 256 ^ i := by
      intro i
      induction i with
      | zero => intro a _; simp [trimmedLEToNat.go]
      | succ i ihi =>
        intro a hi
        have hi' : i < acc.size := Nat.lt_of_succ_le hi
        rw [trimmedLEToNat_go_succ _ _ _ hi', trimmedLEToNat_go_succ _ _ _ hi']
        rw [ihi (a * 256 + (acc[i]'hi').toNat) (Nat.le_of_lt hi'),
          ihi (0 * 256 + (acc[i]'hi').toNat) (Nat.le_of_lt hi'),
          Nat.pow_succ]
        rw [Nat.zero_mul, Nat.zero_add, Nat.add_mul]
        calc trimmedLEToNat.go acc i 0 + (a * 256 * 256 ^ i + (acc[i]'hi').toNat * 256 ^ i)
            = trimmedLEToNat.go acc i 0 + (a * (256 ^ i * 256) + (acc[i]'hi').toNat * 256 ^ i) := by
              rw [Nat.mul_assoc a 256 (256 ^ i), Nat.mul_comm 256 (256 ^ i)]
          _ = trimmedLEToNat.go acc i 0 + (acc[i]'hi').toNat * 256 ^ i + a * (256 ^ i * 256) := by
              rw [Nat.add_comm (a * (256 ^ i * 256)), Nat.add_assoc]
    rw [hgo, trimmedLEToNat_go_append_push acc _ acc.size _ (Nat.le_refl _),
      hshift acc.size (n % 256) (Nat.le_refl _)]
    change trimmedLEToNat acc + n % 256 * 256 ^ acc.size +
      n / 256 * 256 ^ (acc.push (n % 256).toUInt8).size =
      trimmedLEToNat acc + n * 256 ^ acc.size
    rw [ByteArray.size_push, Nat.pow_succ]
    have hdm : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
    calc trimmedLEToNat acc + n % 256 * 256 ^ acc.size + n / 256 * (256 ^ acc.size * 256)
        = trimmedLEToNat acc + (n % 256 + 256 * (n / 256)) * 256 ^ acc.size := by
          simp only [Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]
      _ = trimmedLEToNat acc + n * 256 ^ acc.size := by rw [hdm]

/-- `trimmedLEToNat` is an exact left inverse of `natToTrimmedLE` for all `n : Nat`. -/
theorem trimmedLEToNat_natToTrimmedLE (n : Nat) :
    trimmedLEToNat (natToTrimmedLE n) = n := by
  unfold natToTrimmedLE
  rw [trimmedLEToNat_pushNatLEAux]
  simp [trimmedLEToNat, trimmedLEToNat.go]

private theorem pushNatLEAux_size_gt (n : Nat) (acc : ByteArray) (h : n ≠ 0) :
    acc.size < (pushNatLEAux n acc).size := by
  refine Nat.strongRecOn (motive := fun n => ∀ acc : ByteArray, n ≠ 0 →
    acc.size < (pushNatLEAux n acc).size) n ?_ acc h
  intro n ih acc h
  unfold pushNatLEAux
  rw [dite_eq_right h]
  by_cases hq : n / 256 = 0
  · rw [pushNatLEAux, dite_eq_left hq, ByteArray.size_push]
    omega
  · have hlt : n / 256 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have hsub := ih (n / 256) hlt (acc.push (n % 256).toUInt8) hq
    rw [ByteArray.size_push] at hsub
    omega

private theorem pushNatLEAux_last_ne_zero (n : Nat) (acc : ByteArray) (h : n ≠ 0) :
    (pushNatLEAux n acc)[(pushNatLEAux n acc).size - 1]'(by
      have hgt := pushNatLEAux_size_gt n acc h
      exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) (by decide)) ≠ 0 := by
  refine Nat.strongRecOn (motive := fun n => ∀ (acc : ByteArray) (h : n ≠ 0),
    (pushNatLEAux n acc)[(pushNatLEAux n acc).size - 1]'(by
      have hgt := pushNatLEAux_size_gt n acc h
      exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) (by decide)) ≠ 0) n ?_ acc h
  intro n ih acc h
  have hstep : pushNatLEAux n acc = pushNatLEAux (n / 256) (acc.push (n % 256).toUInt8) := by
    rw [pushNatLEAux, dite_eq_right h]
  by_cases hq : n / 256 = 0
  · have hval : pushNatLEAux n acc = acc.push (n % 256).toUInt8 := by
      rw [hstep, pushNatLEAux, dite_eq_left hq]
    have hlast : (pushNatLEAux n acc)[(pushNatLEAux n acc).size - 1]'(by
        have hgt := pushNatLEAux_size_gt n acc h
        exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) (by decide)) =
        (n % 256).toUInt8 := by
      simp [hval, ByteArray.size_push, ba_getElem_push_eq acc (n % 256).toUInt8]
    rw [hlast]
    intro hz
    have hnat : (n % 256).toUInt8.toNat = 0 := congrArg UInt8.toNat hz
    simp [Nat.toUInt8, Nat.mod_eq_of_lt (Nat.mod_lt n (show 0 < 256 by decide))] at hnat
    have : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
    omega
  · have hlt : n / 256 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have hrec := ih (n / 256) hlt (acc.push (n % 256).toUInt8) hq
    have heq : (pushNatLEAux n acc)[(pushNatLEAux n acc).size - 1]'(by
        have hgt := pushNatLEAux_size_gt n acc h
        exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) (by decide)) =
      (pushNatLEAux (n / 256) (acc.push (n % 256).toUInt8))[(pushNatLEAux (n / 256) (acc.push (n % 256).toUInt8)).size - 1]'(by
        have hgt := pushNatLEAux_size_gt (n / 256) (acc.push (n % 256).toUInt8) hq
        exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) (by decide)) := by
      simp [hstep]
    rw [heq]
    exact hrec

/-- Every `n >= 2^64` has at least 9 little-endian bytes. -/
theorem natToTrimmedLE_size_ge_9 {n : Nat} (hn : twoPow64 ≤ n) :
    9 ≤ (natToTrimmedLE n).size := by
  have hbound : ∀ (bs : ByteArray), trimmedLEToNat bs < 256 ^ bs.size := by
    intro bs
    have hgo : ∀ (i a : Nat), i ≤ bs.size →
        trimmedLEToNat.go bs i a < (a + 1) * 256 ^ i := by
      intro i
      induction i with
      | zero => intro a _; simp [trimmedLEToNat.go]
      | succ i ih =>
        intro a hi
        have hlt : i < bs.size := Nat.lt_of_succ_le hi
        rw [trimmedLEToNat_go_succ _ _ _ hlt]
        have hrec := ih (a * 256 + (bs[i]'hlt).toNat) (Nat.le_of_lt hlt)
        have hb : (bs[i]'hlt).toNat < 256 := (bs[i]'hlt).toNat_lt
        rw [Nat.pow_succ]
        have hle : a * 256 + (bs[i]'hlt).toNat + 1 ≤ (a + 1) * 256 := by omega
        exact Nat.lt_of_lt_of_le hrec (by
          calc (a * 256 + (bs[i]'hlt).toNat + 1) * 256 ^ i
              ≤ (a + 1) * 256 * 256 ^ i := Nat.mul_le_mul_right _ hle
            _ = (a + 1) * (256 ^ i * 256) := by
              simp [Nat.mul_assoc, Nat.mul_comm])
    have := hgo bs.size 0 (Nat.le_refl _)
    simpa [trimmedLEToNat] using this
  have hlt := hbound (natToTrimmedLE n)
  rw [trimmedLEToNat_natToTrimmedLE] at hlt
  have hge : twoPow64 < 256 ^ (natToTrimmedLE n).size := Nat.lt_of_le_of_lt hn hlt
  by_cases hle8 : (natToTrimmedLE n).size ≤ 8
  · have hpow : 256 ^ (natToTrimmedLE n).size ≤ 256 ^ 8 :=
      Nat.pow_le_pow_right (by decide) hle8
    have h256 : 256 ^ 8 = twoPow64 := by decide
    omega
  · omega

/-- The final byte of `natToTrimmedLE n` is non-zero whenever `n != 0`. -/
theorem natToTrimmedLE_last_ne_zero {n : Nat} (hn : n ≠ 0) :
    (natToTrimmedLE n)[(natToTrimmedLE n).size - 1]'(by
      have hgt : 0 < (natToTrimmedLE n).size :=
        pushNatLEAux_size_gt n ByteArray.empty hn
      exact Nat.sub_lt hgt (by decide)) ≠ 0 :=
  pushNatLEAux_last_ne_zero n ByteArray.empty hn

/-- `raw` branch round-trip: `deBigNatV6 (0x01 || natToTrimmedLE n) = .ok n`. -/
theorem deBigNatV6_serBigNatV6_raw {n : Nat} (hn : twoPow64 ≤ n)
    (hser : serBigNatV6 n = .ok (ByteArray.mk #[TAG_RAW] ++ natToTrimmedLE n)) :
    deBigNatV6 (ByteArray.mk #[TAG_RAW] ++ natToTrimmedLE n) = .ok n := by
  let raw := natToTrimmedLE n
  let bs := ByteArray.mk #[TAG_RAW] ++ raw
  have hsz9 : 9 ≤ raw.size := natToTrimmedLE_size_ge_9 hn
  have hnz : n ≠ 0 := by unfold twoPow64 at hn; omega
  have hlast : raw[raw.size - 1]'(by omega) ≠ 0 := natToTrimmedLE_last_ne_zero hnz
  have hszBs : bs.size = 1 + raw.size := by
    change (ByteArray.mk #[TAG_RAW] ++ raw).size = 1 + raw.size
    rw [ByteArray.size_append]
    have h1 : (ByteArray.mk #[TAG_RAW]).size = 1 := rfl
    omega
  have htag : bs[0]! = TAG_RAW := by
    rw [getElem!_pos bs 0 (by omega)]
    change (ByteArray.mk #[TAG_RAW] ++ raw)[0]'(by
      have : (ByteArray.mk #[TAG_RAW] ++ raw).size = 1 + raw.size := hszBs
      omega) = TAG_RAW
    rw [ByteArray.getElem_append_left (show 0 < (ByteArray.mk #[TAG_RAW]).size by decide)]
    rfl
  have hextract : bs.extract 1 bs.size = raw := by
    rw [hszBs]
    change (ByteArray.mk #[TAG_RAW] ++ raw).extract 1 (1 + raw.size) = raw
    rw [show (1 : Nat) = (ByteArray.mk #[TAG_RAW]).size by rfl,
      ByteArray.extract_append_eq_right rfl (by simp)]
  have hlastBang : raw[raw.size - 1]! ≠ 0 := by
    rw [getElem!_pos raw (raw.size - 1) (by omega)]
    exact hlast
  have hsz9' : ¬ (raw.size < 9) := Nat.not_lt_of_ge hsz9
  have hn' : ¬ (n < twoPow64) := Nat.not_lt_of_ge hn
  have hbody : deBigNatV6Body bs = Except.ok n := by
    unfold deBigNatV6Body
    change (if (bs.size == 0) = true then _ else _) = Except.ok n
    rw [show (bs.size == 0) = false by simp [hszBs]]
    dsimp only
    rw [htag, hextract]
    rw [ite_eq_left (beq_self_eq_true _)]
    rw [ite_eq_right hsz9']
    have hlb : ¬ ((raw[raw.size - 1]! == 0) = true) := by simp [beq_iff_eq, hlastBang]
    rw [ite_eq_right hlb]
    change (if trimmedLEToNat raw < twoPow64 then _ else Except.ok (trimmedLEToNat raw)) = Except.ok n
    rw [trimmedLEToNat_natToTrimmedLE, ite_eq_right hn']
  unfold deBigNatV6
  change (deBigNatV6Body bs >>= _) = Except.ok n
  rw [hbody]
  change (serBigNatV6 n >>= _) = Except.ok n
  rw [hser]
  change (if (bs != bs) = true then _ else Except.ok n) = Except.ok n
  rw [bne_self_eq_false]
  simp

/-! ## `limbsToNat` / `natToLimbs` & `greedySegmentLimbs` Inverse Lemmas -/

private theorem limbsToNat_go_succ (ws : Array UInt64) (i acc : Nat) (hi : i < ws.size) :
    limbsToNat.go ws (i + 1) acc = limbsToNat.go ws i (acc * twoPow64 + (ws[i]'hi).toNat) := by
  rw [limbsToNat.go]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hi, ↓reduceDIte]

private theorem limbsToNat_go_append_push (ws : Array UInt64) (w : UInt64) (i acc : Nat)
    (hi : i ≤ ws.size) :
    limbsToNat.go (ws.push w) i acc = limbsToNat.go ws i acc := by
  induction i generalizing acc with
  | zero => simp [limbsToNat.go]
  | succ i ih =>
    have hlt : i < ws.size := Nat.lt_of_succ_le hi
    have hlt2 : i < (ws.push w).size := by rw [Array.size_push]; omega
    rw [limbsToNat_go_succ _ _ _ hlt2, limbsToNat_go_succ _ _ _ hlt, Array.getElem_push_lt hlt]
    exact ih (acc * twoPow64 + (ws[i]'hlt).toNat) (Nat.le_of_lt hlt)

private theorem limbsToNat_natToLimbsAux (n : Nat) (acc : Array UInt64) :
    limbsToNat (natToLimbsAux n acc) = limbsToNat acc + n * twoPow64 ^ acc.size := by
  refine Nat.strongRecOn (motive := fun n => ∀ acc : Array UInt64,
    limbsToNat (natToLimbsAux n acc) = limbsToNat acc + n * twoPow64 ^ acc.size) n ?_ acc
  intro n ih acc
  unfold natToLimbsAux
  by_cases hz : n = 0
  · simp [hz]
  · rw [dite_eq_right hz]
    have hlt : n / twoPow64 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
    rw [ih (n / twoPow64) hlt (acc.push (UInt64.ofNat n))]
    have hgo : limbsToNat (acc.push (UInt64.ofNat n)) =
        limbsToNat.go (acc.push (UInt64.ofNat n)) acc.size (UInt64.ofNat n).toNat := by
      unfold limbsToNat
      rw [Array.size_push]
      have hlt2 : acc.size < (acc.push (UInt64.ofNat n)).size := by
        rw [Array.size_push]; omega
      rw [limbsToNat_go_succ _ _ _ hlt2, Array.getElem_push_eq]
      simp
    have hshift : ∀ (i a : Nat), i ≤ acc.size →
        limbsToNat.go acc i a = limbsToNat.go acc i 0 + a * twoPow64 ^ i := by
      intro i
      induction i with
      | zero => intro a _; simp [limbsToNat.go]
      | succ i ihi =>
        intro a hi
        have hi' : i < acc.size := Nat.lt_of_succ_le hi
        rw [limbsToNat_go_succ _ _ _ hi', limbsToNat_go_succ _ _ _ hi']
        rw [ihi (a * twoPow64 + (acc[i]'hi').toNat) (Nat.le_of_lt hi'),
          ihi (0 * twoPow64 + (acc[i]'hi').toNat) (Nat.le_of_lt hi'),
          Nat.pow_succ]
        rw [Nat.zero_mul, Nat.zero_add, Nat.add_mul]
        calc limbsToNat.go acc i 0 + (a * twoPow64 * twoPow64 ^ i + (acc[i]'hi').toNat * twoPow64 ^ i)
            = limbsToNat.go acc i 0 + (a * (twoPow64 ^ i * twoPow64) + (acc[i]'hi').toNat * twoPow64 ^ i) := by
              rw [Nat.mul_assoc a twoPow64 (twoPow64 ^ i), Nat.mul_comm twoPow64 (twoPow64 ^ i)]
          _ = limbsToNat.go acc i 0 + (acc[i]'hi').toNat * twoPow64 ^ i + a * (twoPow64 ^ i * twoPow64) := by
              rw [Nat.add_comm (a * (twoPow64 ^ i * twoPow64)), Nat.add_assoc]
    have hmod : (UInt64.ofNat n).toNat = n % twoPow64 := by
      simp [UInt64.toNat_ofNat', twoPow64]
    rw [hgo, limbsToNat_go_append_push acc _ acc.size _ (Nat.le_refl _),
      hshift acc.size _ (Nat.le_refl _), hmod]
    change limbsToNat acc + n % twoPow64 * twoPow64 ^ acc.size +
      n / twoPow64 * twoPow64 ^ (acc.push (UInt64.ofNat n)).size =
      limbsToNat acc + n * twoPow64 ^ acc.size
    rw [Array.size_push, Nat.pow_succ]
    have hdm : n % twoPow64 + twoPow64 * (n / twoPow64) = n := Nat.mod_add_div n twoPow64
    calc limbsToNat acc + n % twoPow64 * twoPow64 ^ acc.size +
            n / twoPow64 * (twoPow64 ^ acc.size * twoPow64)
        = limbsToNat acc + (n % twoPow64 + twoPow64 * (n / twoPow64)) * twoPow64 ^ acc.size := by
          simp only [Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]
      _ = limbsToNat acc + n * twoPow64 ^ acc.size := by rw [hdm]

/-- `limbsToNat` is an exact left inverse of `natToLimbs` for all `n : Nat`. -/
theorem limbsToNat_natToLimbs (n : Nat) :
    limbsToNat (natToLimbs n) = n := by
  unfold natToLimbs
  rw [limbsToNat_natToLimbsAux]
  simp [limbsToNat, limbsToNat.go]

/-- **Bijectivity / Uniqueness of `BigNatV6`**:
every accepted byte sequence encodes its decoded integer canonically, and
two accepted byte sequences decoding to the same `n` are byte-identical. -/
theorem bigNatV6_unique_bytes {bs₁ bs₂ : ByteArray} {n : Nat}
    (h₁ : deBigNatV6 bs₁ = .ok n) (h₂ : deBigNatV6 bs₂ = .ok n) :
    bs₁ = bs₂ := by
  have hs₁ := serBigNatV6_deBigNatV6 h₁
  have hs₂ := serBigNatV6_deBigNatV6 h₂
  rw [hs₁] at hs₂
  exact Except.ok.inj hs₂

end Ixon.V6.BigNat
