import IxCCArgument.AccFfi.Claim
import Ix.Claim
import IxCC.Recheck.BinaryCert

set_option autoImplicit false

/-!
# Canonical Wire Codec & Disjointness Proofs (`IxCCArgument.AccFfi.Codec`)

Implements canonical little-endian serialization and fail-closed deserialization for:
- `AccFfiClaim` (`[0xE8, 0x11, 0x00, 0x06]`) and its 64-byte `B2M16` commitment
  `AccFfiClaim.digest64`;
- `AccFfiArtifact` (`.ixffi`, `[0xE9, 0x17, 0x00, 0x06]`).

Proves (strictly in `[propext, Classical.choice, Quot.sound]`):
1. Exact round-trip (`decodeAccFfiClaim_encodeAccFfiClaim`, `decodeAccFfiArtifact_encodeAccFfiArtifact`);
2. Exact canonicality & injectivity (`decodeAccFfiClaim_eq`, `encodeAccFfiClaim_injective`,
   `decodeAccFfiArtifact_eq`, `encodeAccFfiArtifact_injective`);
3. Fail-closed rejection of truncated inputs, bad magic headers, and trailing bytes;
4. Exact `Ix.TagRegistry` registration (`accFfiClaim` / `accFfiArtifact`) and strict
   wire disjointness from all other `Ix.TagRegistry` slots, `Ix.Claim.de`,
   and `IxCC.Recheck.BinaryCert.decodeUnifiedV1`.
-/

namespace IxCC.Argument.AccFfi

/-! ## Low-Level Exact List-Byte Codec Primitives -/

/-- Little-endian `k`-byte encoding of `n`. -/
def encNatLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: encNatLE k (n / 256)

theorem encNatLE_length : ∀ (k n : Nat), (encNatLE k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [encNatLE, encNatLE_length k]

/-- Decode `k` little-endian bytes from the front of `bs`. -/
def decNatLE : Nat → List UInt8 → Except String (Nat × List UInt8)
  | 0, bs => .ok (0, bs)
  | _ + 1, [] => .error "acc-ffi codec: truncated integer"
  | k + 1, b :: rest => do
      let (hi, tail) ← decNatLE k rest
      .ok (b.toNat + 256 * hi, tail)

theorem decNatLE_encNatLE : ∀ (k n : Nat) (suf : List UInt8),
    n < 256 ^ k → decNatLE k (encNatLE k n ++ suf) = .ok (n, suf)
  | 0, n, suf, hlt => by
      have hn : n = 0 := by simp at hlt; omega
      subst hn; rfl
  | k + 1, n, suf, hlt => by
      simp only [encNatLE, List.cons_append, decNatLE, bind, Except.bind]
      have hdiv : n / 256 < 256 ^ k := by
        rw [Nat.pow_succ'] at hlt; omega
      rw [decNatLE_encNatLE k (n / 256) suf hdiv]
      simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
      have hmod : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
        simp [Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 0 < 256))]
      rw [hmod]
      omega

theorem decNatLE_canonical : ∀ (k : Nat) {bs tail : List UInt8} {n : Nat},
    decNatLE k bs = .ok (n, tail) →
    n < 256 ^ k ∧ bs = encNatLE k n ++ tail
  | 0, bs, tail, n, h => by
      simp only [decNatLE, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by decide, rfl⟩
  | _ + 1, [], _, _, h => by simp [decNatLE] at h
  | k + 1, b :: rest, tail, n, h => by
      simp only [decNatLE, bind, Except.bind] at h
      cases hd : decNatLE k rest with
      | error e => rw [hd] at h; cases h
      | ok p =>
          rw [hd] at h
          rcases p with ⟨hi, t'⟩
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hhi, hrest⟩ := decNatLE_canonical k hd
          have hb : b.toNat < 256 := b.toBitVec.isLt
          have hlt : b.toNat + 256 * hi < 256 ^ (k + 1) := by
            rw [Nat.pow_succ']; omega
          refine ⟨hlt, ?_⟩
          simp only [encNatLE, List.cons_append]
          have hmod : UInt8.ofNat ((b.toNat + 256 * hi) % 256) = b := by
            have h1 : (b.toNat + 256 * hi) % 256 = b.toNat := by omega
            rw [h1, UInt8.ofNat_toNat]
          have hdiv : (b.toNat + 256 * hi) / 256 = hi := by omega
          rw [hmod, hdiv, hrest]

/-- Encode a single byte. -/
def encU8 (b : UInt8) : List UInt8 := [b]

/-- Decode a single byte. -/
def decU8 : List UInt8 → Except String (UInt8 × List UInt8)
  | [] => .error "acc-ffi codec: unexpected end of input"
  | b :: rest => .ok (b, rest)

theorem decU8_canonical {bs tail : List UInt8} {b : UInt8}
    (h : decU8 bs = .ok (b, tail)) : bs = b :: tail := by
  cases bs with
  | nil => cases h
  | cons x xs =>
      simp only [decU8, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- Encode a `Bool` as `0x00` or `0x01`. -/
def encBool (b : Bool) : List UInt8 := [if b then 0x01 else 0x00]

/-- Decode a strict canonical `Bool` (`0x00` or `0x01`). -/
def decBool : List UInt8 → Except String (Bool × List UInt8)
  | [] => .error "acc-ffi codec: truncated bool"
  | b :: rest =>
      if b == 0x00 then .ok (false, rest)
      else if b == 0x01 then .ok (true, rest)
      else .error "acc-ffi codec: invalid bool tag"

theorem decBool_encBool (b : Bool) (suf : List UInt8) :
    decBool (encBool b ++ suf) = .ok (b, suf) := by
  cases b <;> rfl

theorem decBool_canonical {bs tail : List UInt8} {b : Bool}
    (h : decBool bs = .ok (b, tail)) : bs = encBool b ++ tail := by
  cases bs with
  | nil => cases h
  | cons x xs =>
      unfold decBool at h
      by_cases h0 : (x == 0x00) = true
      · simp only [h0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hx : x = 0x00 := beq_iff_eq.mp h0
        subst hx; rfl
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : (x == 0x01) = true
        · simp only [h1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hx : x = 0x01 := beq_iff_eq.mp h1
          subst hx; rfl
        · simp [h1] at h

/-- Encode a `UInt64` in 8 little-endian bytes. -/
def encU64 (v : UInt64) : List UInt8 := encNatLE 8 v.toNat

/-- Decode an 8-byte little-endian `UInt64`. -/
def decU64 (bs : List UInt8) : Except String (UInt64 × List UInt8) := do
  let (n, rest) ← decNatLE 8 bs
  .ok (UInt64.ofNat n, rest)

theorem decU64_encU64 (v : UInt64) (suf : List UInt8) :
    decU64 (encU64 v ++ suf) = .ok (v, suf) := by
  unfold decU64 encU64
  have hlt : v.toNat < 256 ^ 8 := by
    have := v.toNat_lt_size; simp only [UInt64.size] at this; omega
  simp only [bind, Except.bind, decNatLE_encNatLE 8 v.toNat suf hlt, UInt64.ofNat_toNat]

theorem decU64_canonical {bs tail : List UInt8} {v : UInt64}
    (h : decU64 bs = .ok (v, tail)) : bs = encU64 v ++ tail := by
  unfold decU64 at h
  simp only [bind, Except.bind] at h
  cases hd : decNatLE 8 bs with
  | error e => rw [hd] at h; cases h
  | ok p =>
      rw [hd] at h
      rcases p with ⟨n, t'⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlt, hbs⟩ := decNatLE_canonical 8 hd
      have htn : (UInt64.ofNat n).toNat = n := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      simp only [encU64, htn]
      exact hbs

/-- Decode exactly `n` raw bytes into a `ByteArray`. -/
def decExactBytes (n : Nat) (bs : List UInt8) : Except String (ByteArray × List UInt8) :=
  if bs.length < n then
    .error "acc-ffi codec: truncated byte slice"
  else
    .ok (⟨(bs.take n).toArray⟩, bs.drop n)

private theorem byteArray_toList_length (a : ByteArray) : a.data.toList.length = a.size :=
  Array.length_toList

private theorem byteArray_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  have hd : (a.data == b.data) = true := h
  exact ByteArray.ext (eq_of_beq hd)

theorem decExactBytes_append (a : ByteArray) (suf : List UInt8) :
    decExactBytes a.size (a.data.toList ++ suf) = .ok (a, suf) := by
  unfold decExactBytes
  have ha : a.data.toList.length = a.size := byteArray_toList_length a
  have hlen : (a.data.toList ++ suf).length = a.size + suf.length := by
    rw [List.length_append, ha]
  have hnotlt : ¬ (a.data.toList ++ suf).length < a.size := by omega
  have htake : (a.data.toList ++ suf).take a.size = a.data.toList := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (a.data.toList ++ suf).drop a.size = suf := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  rw [ite_eq_right hnotlt, htake, hdrop]

theorem decExactBytes_canonical {n : Nat} {bs tail : List UInt8} {a : ByteArray}
    (h : decExactBytes n bs = .ok (a, tail)) :
    a.size = n ∧ bs = a.data.toList ++ tail := by
  unfold decExactBytes at h
  split at h
  · cases h
  · rename_i hge
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlen : (bs.take n).length = n := by simp; omega
    refine ⟨?_, ?_⟩
    · change (bs.take n).toArray.size = n
      rw [List.size_toArray]; exact hlen
    · change bs = (bs.take n).toArray.toList ++ bs.drop n
      rw [List.toList_toArray, List.take_append_drop]

/-- Decode an exact 64-byte `Address`. -/
def decAddress64 (bs : List UInt8) : Except String (Address × List UInt8) := do
  let (raw, rest) ← decExactBytes 64 bs
  .ok (⟨raw⟩, rest)

theorem decAddress64_append (a : Address) (hsz : a.hash.size = 64) (suf : List UInt8) :
    decAddress64 (a.hash.data.toList ++ suf) = .ok (a, suf) := by
  unfold decAddress64
  simp only [bind, Except.bind, ← hsz, decExactBytes_append]

theorem decAddress64_canonical {bs tail : List UInt8} {a : Address}
    (h : decAddress64 bs = .ok (a, tail)) :
    a.hash.size = 64 ∧ bs = a.hash.data.toList ++ tail := by
  unfold decAddress64 at h
  simp only [bind, Except.bind] at h
  cases hd : decExactBytes 64 bs with
  | error e => rw [hd] at h; cases h
  | ok p =>
      rw [hd] at h
      rcases p with ⟨raw, t'⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact decExactBytes_canonical hd

/-- Check and consume an exact fixed magic prefix `pfx`. -/
def decMagic (pfx : List UInt8) (bs : List UInt8) : Except String (List UInt8) :=
  if bs.length < pfx.length then
    .error "acc-ffi codec: truncated magic header"
  else if bs.take pfx.length != pfx then
    .error "acc-ffi codec: invalid magic header"
  else
    .ok (bs.drop pfx.length)

theorem decMagic_append (pfx suf : List UInt8) :
    decMagic pfx (pfx ++ suf) = .ok suf := by
  unfold decMagic
  have h2 : (pfx ++ suf).take pfx.length = pfx := by simp
  have h3 : (pfx ++ suf).drop pfx.length = suf := by simp
  simp [h2, h3]

theorem decMagic_canonical {pfx bs tail : List UInt8}
    (h : decMagic pfx bs = .ok tail) : bs = pfx ++ tail := by
  unfold decMagic at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hge hne
      simp only [Except.ok.injEq] at h
      subst h
      have heq : bs.take pfx.length = pfx := by
        cases hbeq : (bs.take pfx.length == pfx) with
        | false => simp [bne, hbeq] at hne
        | true => exact beq_iff_eq.mp hbeq
      calc bs = bs.take pfx.length ++ bs.drop pfx.length := (List.take_append_drop pfx.length bs).symm
        _ = pfx ++ bs.drop pfx.length := by rw [heq]

/-- Encode a valid symbol name as `u32(utf8Len) || utf8Bytes`. -/
def encSymbolName (s : String) : List UInt8 :=
  encNatLE 4 s.toUTF8.size ++ s.toUTF8.data.toList

/-- Decode a non-empty NUL-free UTF-8 symbol name framed by `u32` byte length. -/
def decSymbolName (bs : List UInt8) : Except String (String × List UInt8) := do
  let (len, rest1) ← decNatLE 4 bs
  let (raw, rest2) ← decExactBytes len rest1
  match String.fromUTF8? raw with
  | none => .error "acc-ffi codec: invalid UTF-8 symbolName"
  | some s =>
      if s.toUTF8 != raw then
        .error "acc-ffi codec: non-canonical UTF-8 symbolName"
      else if !validSymbolName s then
        .error "acc-ffi codec: empty or NUL-containing symbolName"
      else
        .ok (s, rest2)

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  change String.fromUTF8? s.toByteArray = some s
  simp [String.fromUTF8?, s.isValidUTF8]

private theorem byteArray_bne_self (a : ByteArray) : (a != a) = false := by
  change (!(a.data == a.data)) = false
  simp

theorem decSymbolName_encSymbolName (s : String) (hval : validSymbolName s = true)
    (suf : List UInt8) :
    decSymbolName (encSymbolName s ++ suf) = .ok (s, suf) := by
  have hlt : s.toUTF8.size < 256 ^ 4 := by
    unfold validSymbolName at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    exact hval.2
  unfold decSymbolName encSymbolName
  rw [List.append_assoc]
  simp only [bind, Except.bind, decNatLE_encNatLE 4 s.toUTF8.size _ hlt,
    decExactBytes_append, fromUTF8?_toUTF8, byteArray_bne_self, hval,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem decSymbolName_canonical {bs tail : List UInt8} {s : String}
    (h : decSymbolName bs = .ok (s, tail)) :
    validSymbolName s = true ∧ bs = encSymbolName s ++ tail := by
  unfold decSymbolName at h
  simp only [bind, Except.bind] at h
  cases hlen : decNatLE 4 bs with
  | error e => rw [hlen] at h; cases h
  | ok p1 =>
      rcases p1 with ⟨len, r1⟩
      rw [hlen] at h; dsimp only at h
      cases hraw : decExactBytes len r1 with
      | error e => rw [hraw] at h; cases h
      | ok p2 =>
          rcases p2 with ⟨raw, r2⟩
          rw [hraw] at h; dsimp only at h
          cases hstr : String.fromUTF8? raw with
          | none => rw [hstr] at h; cases h
          | some s' =>
              rw [hstr] at h; dsimp only at h
              split at h
              · cases h
              · rename_i hcan
                split at h
                · cases h
                · rename_i hval
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨hsEq, hrEq⟩ := h
                  subst hsEq; subst hrEq
                  have hrawEq : s'.toUTF8 = raw := by
                    exact byteArray_eq_of_beq (by
                      cases hb : (s'.toUTF8 == raw) with
                      | false => exfalso; exact hcan (by change (!(s'.toUTF8 == raw)) = true; rw [hb]; rfl)
                      | true => rfl)
                  have hval' : validSymbolName s' = true := by
                    cases hv : validSymbolName s'
                    · simp [hv] at hval
                    · rfl
                  obtain ⟨_, hbs⟩ := decNatLE_canonical 4 hlen
                  obtain ⟨hsz, hr1⟩ := decExactBytes_canonical hraw
                  refine ⟨hval', ?_⟩
                  rw [hbs, hr1, ← hsz, ← hrawEq]
                  simp [encSymbolName, List.append_assoc]

/-- Encode a `u64`-length-prefixed `ByteArray`. -/
def encLenBytes64 (data : ByteArray) : List UInt8 :=
  encNatLE 8 data.size ++ data.data.toList

/-- Decode a `u64`-length-prefixed `ByteArray`. -/
def decLenBytes64 (bs : List UInt8) : Except String (ByteArray × List UInt8) := do
  let (len, r1) ← decNatLE 8 bs
  decExactBytes len r1

theorem decLenBytes64_encLenBytes64 (data : ByteArray) (hlt : data.size < u64Limit)
    (suf : List UInt8) :
    decLenBytes64 (encLenBytes64 data ++ suf) = .ok (data, suf) := by
  unfold decLenBytes64 encLenBytes64
  rw [List.append_assoc]
  have hlt' : data.size < 256 ^ 8 := by unfold u64Limit at hlt; omega
  simp only [bind, Except.bind, decNatLE_encNatLE 8 data.size _ hlt', decExactBytes_append]

theorem decLenBytes64_canonical {bs tail : List UInt8} {data : ByteArray}
    (h : decLenBytes64 bs = .ok (data, tail)) :
    data.size < u64Limit ∧ bs = encLenBytes64 data ++ tail := by
  unfold decLenBytes64 at h
  simp only [bind, Except.bind] at h
  cases hlen : decNatLE 8 bs with
  | error e => rw [hlen] at h; cases h
  | ok p1 =>
      rcases p1 with ⟨len, r1⟩
      rw [hlen] at h; dsimp only at h
      obtain ⟨hlt, hbs⟩ := decNatLE_canonical 8 hlen
      obtain ⟨hsz, hr1⟩ := decExactBytes_canonical h
      refine ⟨by unfold u64Limit; omega, ?_⟩
      rw [hbs, hr1, ← hsz]
      simp [encLenBytes64, List.append_assoc]

/-! ## `ExternAbi` Wire Codec -/

/-- Canonical 21-byte encoding of `ExternAbi`. -/
def encAbiList (abi : ExternAbi) : List UInt8 :=
  encU8 abi.regArity ++
  encU8 abi.argRegMask ++
  encU8 abi.stackParamWords ++
  encU8 abi.retRegs ++
  encU64 abi.maxStackBytes ++
  encU64 abi.isaFeatureMask ++
  encBool abi.ctRequired

/-- Fail-closed decoder for `ExternAbi` enforcing `ExternAbi.wf`. -/
def decAbiList (bs : List UInt8) : Except String (ExternAbi × List UInt8) := do
  let (regArity, r1) ← decU8 bs
  let (argRegMask, r2) ← decU8 r1
  let (stackParamWords, r3) ← decU8 r2
  let (retRegs, r4) ← decU8 r3
  let (maxStackBytes, r5) ← decU64 r4
  let (isaFeatureMask, r6) ← decU64 r5
  let (ctRequired, r7) ← decBool r6
  let abi : ExternAbi := {
    regArity, argRegMask, stackParamWords, retRegs, maxStackBytes, isaFeatureMask, ctRequired
  }
  if !abi.wfBool then
    .error "acc-ffi codec: malformed ExternAbi"
  else
    .ok (abi, r7)

theorem decAbiList_encAbiList (abi : ExternAbi) (hwf : abi.wf) (suf : List UInt8) :
    decAbiList (encAbiList abi ++ suf) = .ok (abi, suf) := by
  have hwfB : abi.wfBool = true := (externAbi_wfBool_eq_true_iff abi).mpr hwf
  unfold decAbiList encAbiList
  simp only [encU8, List.append_assoc, List.cons_append, List.nil_append,
    decU8, bind, Except.bind, decU64_encU64, decBool_encBool, hwfB,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem decAbiList_canonical {bs tail : List UInt8} {abi : ExternAbi}
    (h : decAbiList bs = .ok (abi, tail)) :
    abi.wf ∧ bs = encAbiList abi ++ tail := by
  unfold decAbiList at h
  simp only [bind, Except.bind] at h
  cases h1 : decU8 bs with
  | error _ => rw [h1] at h; cases h
  | ok p1 =>
    rcases p1 with ⟨b0, r1⟩; rw [h1] at h; dsimp only at h
    cases h2 : decU8 r1 with
    | error _ => rw [h2] at h; cases h
    | ok p2 =>
      rcases p2 with ⟨b1, r2⟩; rw [h2] at h; dsimp only at h
      cases h3 : decU8 r2 with
      | error _ => rw [h3] at h; cases h
      | ok p3 =>
        rcases p3 with ⟨b2, r3⟩; rw [h3] at h; dsimp only at h
        cases h4 : decU8 r3 with
        | error _ => rw [h4] at h; cases h
        | ok p4 =>
          rcases p4 with ⟨b3, r4⟩; rw [h4] at h; dsimp only at h
          cases h5 : decU64 r4 with
          | error _ => rw [h5] at h; cases h
          | ok p5 =>
            rcases p5 with ⟨u0, r5⟩; rw [h5] at h; dsimp only at h
            cases h6 : decU64 r5 with
            | error _ => rw [h6] at h; cases h
            | ok p6 =>
              rcases p6 with ⟨u1, r6⟩; rw [h6] at h; dsimp only at h
              cases h7 : decBool r6 with
              | error _ => rw [h7] at h; cases h
              | ok p7 =>
                rcases p7 with ⟨ct, r7⟩; rw [h7] at h; dsimp only at h
                let abi0 : ExternAbi := {
                  regArity := b0, argRegMask := b1, stackParamWords := b2,
                  retRegs := b3, maxStackBytes := u0, isaFeatureMask := u1, ctRequired := ct
                }
                change (if (!abi0.wfBool) = true then _ else Except.ok (abi0, r7)) = _ at h
                split at h
                · cases h
                · rename_i hwfN
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hwfB : abi0.wfBool = true := by
                    cases hb : abi0.wfBool
                    · simp [hb] at hwfN
                    · rfl
                  have hr1 := decU8_canonical h1
                  have hr2 := decU8_canonical h2
                  have hr3 := decU8_canonical h3
                  have hr4 := decU8_canonical h4
                  have hr5 := decU64_canonical h5
                  have hr6 := decU64_canonical h6
                  have hr7 := decBool_canonical h7
                  refine ⟨(externAbi_wfBool_eq_true_iff abi0).mp hwfB, ?_⟩
                  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7]
                  simp [encAbiList, encU8, abi0, List.append_assoc]

/-! ## `AccFfiClaim` (`E8 11 00 06`) Canonical Wire Codec & 64-Byte `B2M16` Digest -/

/-- Canonical byte-list encoding of `AccFfiClaim` beginning with `[0xE8, 0x11, 0x00, 0x06]`. -/
def encClaimList (c : AccFfiClaim) : List UInt8 :=
  accFfiClaimMagicList ++
  c.specConstAddr.hash.data.toList ++
  encSymbolName c.symbolName ++
  c.codeHash64.data.toList ++
  encNatLE 8 c.retOffset ++
  encAbiList c.abi ++
  c.specDigest.hash.data.toList ++
  c.roleBinding.hash.data.toList ++
  c.refinementTheoremAddr.hash.data.toList

/-- Canonical `ByteArray` encoding of `AccFfiClaim`. -/
def encodeAccFfiClaim (c : AccFfiClaim) : ByteArray :=
  ⟨(encClaimList c).toArray⟩

/-- Canonical 64-byte `B2M16` (`BLAKE2b-512` 16 KiB Merkle) commitment digest of `AccFfiClaim`.
Bound directly into `V7Header.claimDigest64` and the STARK LogUp public statement claims. -/
def AccFfiClaim.digest64 (c : AccFfiClaim) : ByteArray :=
  (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (encodeAccFfiClaim c)).hash

theorem AccFfiClaim.digest64_size (c : AccFfiClaim) : c.digest64.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size (encodeAccFfiClaim c)

/-- Fail-closed prefix decoder for `AccFfiClaim`. -/
def decClaimPrefix (bs : List UInt8) : Except String (AccFfiClaim × List UInt8) := do
  let r0 ← decMagic accFfiClaimMagicList bs
  let (specConstAddr, r1) ← decAddress64 r0
  let (symbolName, r2) ← decSymbolName r1
  let (codeHash64, r3) ← decExactBytes 64 r2
  let (retOffset, r4) ← decNatLE 8 r3
  let (abi, r5) ← decAbiList r4
  let (specDigest, r6) ← decAddress64 r5
  let (roleBinding, r7) ← decAddress64 r6
  let (refinementTheoremAddr, r8) ← decAddress64 r7
  .ok ({ specConstAddr, symbolName, codeHash64, retOffset, abi,
         specDigest, roleBinding, refinementTheoremAddr }, r8)

/-- Fail-closed exact decoder for `AccFfiClaim` (rejects truncation, bad magic, and trailing bytes). -/
def decodeAccFfiClaim (bytes : ByteArray) : Except String AccFfiClaim := do
  let (c, rest) ← decClaimPrefix bytes.data.toList
  if !rest.isEmpty then
    .error "acc-ffi codec: trailing bytes after AccFfiClaim"
  else
    .ok c

theorem decClaimPrefix_encClaimList (c : AccFfiClaim) (hwf : c.wf) (suf : List UInt8) :
    decClaimPrefix (encClaimList c ++ suf) = .ok (c, suf) := by
  obtain ⟨hspec, hsym, hcode, hret, habi, hsd, hrb, href⟩ := hwf
  have hret' : c.retOffset < 256 ^ 8 := by unfold u64Limit at hret; omega
  unfold decClaimPrefix encClaimList
  simp only [List.append_assoc, bind, Except.bind, decMagic_append,
    decAddress64_append _ hspec, decSymbolName_encSymbolName _ hsym,
    ← hcode, decExactBytes_append, decNatLE_encNatLE 8 c.retOffset _ hret',
    decAbiList_encAbiList _ habi, decAddress64_append _ hsd,
    decAddress64_append _ hrb, decAddress64_append _ href]

/-- Exact round-trip for every well-formed `AccFfiClaim`. -/
theorem decodeAccFfiClaim_encodeAccFfiClaim (c : AccFfiClaim) (hwf : c.wf) :
    decodeAccFfiClaim (encodeAccFfiClaim c) = .ok c := by
  unfold decodeAccFfiClaim encodeAccFfiClaim
  have h := decClaimPrefix_encClaimList c hwf []
  rw [List.append_nil] at h
  simp [h, bind, Except.bind]

theorem decClaimPrefix_canonical {bs tail : List UInt8} {c : AccFfiClaim}
    (h : decClaimPrefix bs = .ok (c, tail)) :
    c.wf ∧ bs = encClaimList c ++ tail := by
  unfold decClaimPrefix at h
  simp only [bind, Except.bind] at h
  cases hm : decMagic accFfiClaimMagicList bs with
  | error _ => rw [hm] at h; cases h
  | ok r0 =>
    rw [hm] at h; dsimp only at h
    cases h1 : decAddress64 r0 with
    | error _ => rw [h1] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨specConstAddr, r1⟩; rw [h1] at h; dsimp only at h
      cases h2 : decSymbolName r1 with
      | error _ => rw [h2] at h; cases h
      | ok p2 =>
        rcases p2 with ⟨symbolName, r2⟩; rw [h2] at h; dsimp only at h
        cases h3 : decExactBytes 64 r2 with
        | error _ => rw [h3] at h; cases h
        | ok p3 =>
          rcases p3 with ⟨codeHash64, r3⟩; rw [h3] at h; dsimp only at h
          cases h4 : decNatLE 8 r3 with
          | error _ => rw [h4] at h; cases h
          | ok p4 =>
            rcases p4 with ⟨retOffset, r4⟩; rw [h4] at h; dsimp only at h
            cases h5 : decAbiList r4 with
            | error _ => rw [h5] at h; cases h
            | ok p5 =>
              rcases p5 with ⟨abi, r5⟩; rw [h5] at h; dsimp only at h
              cases h6 : decAddress64 r5 with
              | error _ => rw [h6] at h; cases h
              | ok p6 =>
                rcases p6 with ⟨specDigest, r6⟩; rw [h6] at h; dsimp only at h
                cases h7 : decAddress64 r6 with
                | error _ => rw [h7] at h; cases h
                | ok p7 =>
                  rcases p7 with ⟨roleBinding, r7⟩; rw [h7] at h; dsimp only at h
                  cases h8 : decAddress64 r7 with
                  | error _ => rw [h8] at h; cases h
                  | ok p8 =>
                    rcases p8 with ⟨refinementTheoremAddr, r8⟩; rw [h8] at h; dsimp only at h
                    simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have hr0 := decMagic_canonical hm
                    obtain ⟨hs1, hr1⟩ := decAddress64_canonical h1
                    obtain ⟨hs2, hr2⟩ := decSymbolName_canonical h2
                    obtain ⟨hs3, hr3⟩ := decExactBytes_canonical h3
                    obtain ⟨hs4, hr4⟩ := decNatLE_canonical 8 h4
                    obtain ⟨hs5, hr5⟩ := decAbiList_canonical h5
                    obtain ⟨hs6, hr6⟩ := decAddress64_canonical h6
                    obtain ⟨hs7, hr7⟩ := decAddress64_canonical h7
                    obtain ⟨hs8, hr8⟩ := decAddress64_canonical h8
                    refine ⟨⟨hs1, hs2, hs3, by unfold u64Limit; omega, hs5, hs6, hs7, hs8⟩, ?_⟩
                    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
                    simp [encClaimList, List.append_assoc]

/-- Exact canonicality of `decodeAccFfiClaim`: decoded claims are well-formed and re-encode
byte-identically to the input. -/
theorem decodeAccFfiClaim_eq {bytes : ByteArray} {c : AccFfiClaim}
    (h : decodeAccFfiClaim bytes = .ok c) :
    c.wf ∧ encodeAccFfiClaim c = bytes := by
  unfold decodeAccFfiClaim at h
  simp only [bind, Except.bind] at h
  cases hp : decClaimPrefix bytes.data.toList with
  | error _ => rw [hp] at h; cases h
  | ok p =>
      rcases p with ⟨c', rest⟩
      rw [hp] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hne
        simp only [Except.ok.injEq] at h
        subst h
        have hnil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => simp at hne
        subst hnil
        obtain ⟨hwf, hbs⟩ := decClaimPrefix_canonical hp
        rw [List.append_nil] at hbs
        refine ⟨hwf, ?_⟩
        unfold encodeAccFfiClaim
        cases bytes with
        | mk data =>
            congr 1
            rw [← hbs]

/-- Injectivity of `encodeAccFfiClaim` on well-formed claims. -/
theorem encodeAccFfiClaim_injective {c₁ c₂ : AccFfiClaim} (h₁ : c₁.wf) (h₂ : c₂.wf)
    (heq : encodeAccFfiClaim c₁ = encodeAccFfiClaim c₂) : c₁ = c₂ := by
  have d1 := decodeAccFfiClaim_encodeAccFfiClaim c₁ h₁
  have d2 := decodeAccFfiClaim_encodeAccFfiClaim c₂ h₂
  rw [heq] at d1
  exact Except.ok.inj (d1.symm.trans d2)

/-- Fail-closed: `decodeAccFfiClaim` rejects any input truncated below the 4-byte magic header. -/
theorem decodeAccFfiClaim_rejects_truncated {bytes : ByteArray} (hlt : bytes.size < 4) :
    (decodeAccFfiClaim bytes).isOk = false := by
  have hl : bytes.data.toList.length < accFfiClaimMagicList.length := by
    rw [byteArray_toList_length]; exact hlt
  have hm : decMagic accFfiClaimMagicList bytes.data.toList =
      .error "acc-ffi codec: truncated magic header" := by
    unfold decMagic; rw [ite_eq_left hl]
  unfold decodeAccFfiClaim decClaimPrefix
  simp only [bind, Except.bind, hm]
  rfl

/-- Fail-closed: `decodeAccFfiClaim` rejects any trailing bytes appended after a valid claim. -/
theorem decodeAccFfiClaim_rejects_trailing {c : AccFfiClaim} (hwf : c.wf)
    {extra : ByteArray} (hpos : 0 < extra.size) :
    (decodeAccFfiClaim (encodeAccFfiClaim c ++ extra)).isOk = false := by
  unfold decodeAccFfiClaim encodeAccFfiClaim
  have hlist : ((⟨(encClaimList c).toArray⟩ : ByteArray) ++ extra).data.toList =
      encClaimList c ++ extra.data.toList := by
    simp [ByteArray.data_append]
  rw [hlist]
  have hp := decClaimPrefix_encClaimList c hwf extra.data.toList
  have hne : extra.data.toList.isEmpty = false := by
    cases h : extra.data.toList with
    | nil =>
        have h0 : extra.size = 0 := by rw [← byteArray_toList_length, h]; rfl
        omega
    | cons _ _ => rfl
  simp only [bind, Except.bind, hp, hne, Bool.not_false, ↓reduceIte]
  rfl

/-! ## `AccFfiArtifact` (`.ixffi`, `E9 17 00 06`) Canonical Wire Codec -/

/-- Canonical byte-list encoding of `AccFfiArtifact` beginning with `[0xE9, 0x17, 0x00, 0x06]`. -/
def encArtifactList (a : AccFfiArtifact) : List UInt8 :=
  accFfiArtifactMagicList ++
  encClaimList a.claim ++
  encLenBytes64 a.codeBytes ++
  encLenBytes64 a.starkEnvelope

/-- Canonical `ByteArray` encoding of `AccFfiArtifact` (`.ixffi`). -/
def encodeAccFfiArtifact (a : AccFfiArtifact) : ByteArray :=
  ⟨(encArtifactList a).toArray⟩

/-- Fail-closed prefix decoder for `AccFfiArtifact`. -/
def decArtifactPrefix (bs : List UInt8) : Except String (AccFfiArtifact × List UInt8) := do
  let r0 ← decMagic accFfiArtifactMagicList bs
  let (claim, r1) ← decClaimPrefix r0
  let (codeBytes, r2) ← decLenBytes64 r1
  let (starkEnvelope, r3) ← decLenBytes64 r2
  .ok ({ claim, codeBytes, starkEnvelope }, r3)

/-- Fail-closed exact decoder for `.ixffi` (`AccFfiArtifact`) files. -/
def decodeAccFfiArtifact (bytes : ByteArray) : Except String AccFfiArtifact := do
  let (a, rest) ← decArtifactPrefix bytes.data.toList
  if !rest.isEmpty then
    .error "acc-ffi codec: trailing bytes after AccFfiArtifact"
  else
    .ok a

theorem decArtifactPrefix_encArtifactList (a : AccFfiArtifact) (hwf : a.wf) (suf : List UInt8) :
    decArtifactPrefix (encArtifactList a ++ suf) = .ok (a, suf) := by
  obtain ⟨hc, hcode, henv⟩ := hwf
  unfold decArtifactPrefix encArtifactList
  simp only [List.append_assoc, bind, Except.bind, decMagic_append,
    decClaimPrefix_encClaimList _ hc, decLenBytes64_encLenBytes64 _ hcode,
    decLenBytes64_encLenBytes64 _ henv]

/-- Exact round-trip for every well-formed `AccFfiArtifact`. -/
theorem decodeAccFfiArtifact_encodeAccFfiArtifact (a : AccFfiArtifact) (hwf : a.wf) :
    decodeAccFfiArtifact (encodeAccFfiArtifact a) = .ok a := by
  unfold decodeAccFfiArtifact encodeAccFfiArtifact
  have h := decArtifactPrefix_encArtifactList a hwf []
  rw [List.append_nil] at h
  simp [h, bind, Except.bind]

/-- Exact canonicality of `decodeAccFfiArtifact`: decoded artifacts are well-formed and
re-encode byte-identically to the input. -/
theorem decodeAccFfiArtifact_eq {bytes : ByteArray} {a : AccFfiArtifact}
    (h : decodeAccFfiArtifact bytes = .ok a) :
    a.wf ∧ encodeAccFfiArtifact a = bytes := by
  unfold decodeAccFfiArtifact at h
  simp only [bind, Except.bind] at h
  cases hp : decArtifactPrefix bytes.data.toList with
  | error _ => rw [hp] at h; cases h
  | ok p =>
      rcases p with ⟨a', rest⟩
      rw [hp] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hne
        simp only [Except.ok.injEq] at h
        subst h
        have hnil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => simp at hne
        subst hnil
        unfold decArtifactPrefix at hp
        simp only [bind, Except.bind] at hp
        cases hm : decMagic accFfiArtifactMagicList bytes.data.toList with
        | error _ => rw [hm] at hp; cases hp
        | ok r0 =>
          rw [hm] at hp; dsimp only at hp
          cases h1 : decClaimPrefix r0 with
          | error _ => rw [h1] at hp; cases hp
          | ok p1 =>
            rcases p1 with ⟨claim, r1⟩; rw [h1] at hp; dsimp only at hp
            cases h2 : decLenBytes64 r1 with
            | error _ => rw [h2] at hp; cases hp
            | ok p2 =>
              rcases p2 with ⟨codeBytes, r2⟩; rw [h2] at hp; dsimp only at hp
              cases h3 : decLenBytes64 r2 with
              | error _ => rw [h3] at hp; cases hp
              | ok p3 =>
                rcases p3 with ⟨starkEnvelope, r3⟩; rw [h3] at hp; dsimp only at hp
                simp only [Except.ok.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                have hr0 := decMagic_canonical hm
                obtain ⟨hwc, hr1⟩ := decClaimPrefix_canonical h1
                obtain ⟨hszC, hr2⟩ := decLenBytes64_canonical h2
                obtain ⟨hszE, hr3⟩ := decLenBytes64_canonical h3
                refine ⟨⟨hwc, hszC, hszE⟩, ?_⟩
                unfold encodeAccFfiArtifact
                have hbs : bytes.data.toList = encArtifactList ⟨claim, codeBytes, starkEnvelope⟩ := by
                  rw [hr0, hr1, hr2, hr3]
                  simp [encArtifactList, List.append_assoc]
                cases bytes with
                | mk data =>
                    congr 1
                    rw [← hbs]

/-- Injectivity of `encodeAccFfiArtifact` on well-formed artifacts. -/
theorem encodeAccFfiArtifact_injective {a₁ a₂ : AccFfiArtifact} (h₁ : a₁.wf) (h₂ : a₂.wf)
    (heq : encodeAccFfiArtifact a₁ = encodeAccFfiArtifact a₂) : a₁ = a₂ := by
  have d1 := decodeAccFfiArtifact_encodeAccFfiArtifact a₁ h₁
  have d2 := decodeAccFfiArtifact_encodeAccFfiArtifact a₂ h₂
  rw [heq] at d1
  exact Except.ok.inj (d1.symm.trans d2)

/-- Fail-closed: `decodeAccFfiArtifact` rejects any input truncated below the 4-byte magic header. -/
theorem decodeAccFfiArtifact_rejects_truncated {bytes : ByteArray} (hlt : bytes.size < 4) :
    (decodeAccFfiArtifact bytes).isOk = false := by
  have hl : bytes.data.toList.length < accFfiArtifactMagicList.length := by
    rw [byteArray_toList_length]; exact hlt
  have hm : decMagic accFfiArtifactMagicList bytes.data.toList =
      .error "acc-ffi codec: truncated magic header" := by
    unfold decMagic; rw [ite_eq_left hl]
  unfold decodeAccFfiArtifact decArtifactPrefix
  simp only [bind, Except.bind, hm]
  rfl

/-- Fail-closed: `decodeAccFfiArtifact` rejects any trailing bytes after a valid artifact. -/
theorem decodeAccFfiArtifact_rejects_trailing {a : AccFfiArtifact} (hwf : a.wf)
    {extra : ByteArray} (hpos : 0 < extra.size) :
    (decodeAccFfiArtifact (encodeAccFfiArtifact a ++ extra)).isOk = false := by
  unfold decodeAccFfiArtifact encodeAccFfiArtifact
  have hlist : ((⟨(encArtifactList a).toArray⟩ : ByteArray) ++ extra).data.toList =
      encArtifactList a ++ extra.data.toList := by
    simp [ByteArray.data_append]
  rw [hlist]
  have hp := decArtifactPrefix_encArtifactList a hwf extra.data.toList
  have hne : extra.data.toList.isEmpty = false := by
    cases h : extra.data.toList with
    | nil =>
        have h0 : extra.size = 0 := by rw [← byteArray_toList_length, h]; rfl
        omega
    | cons _ _ => rfl
  simp only [bind, Except.bind, hp, hne, Bool.not_false, ↓reduceIte]
  rfl

/-- Fail-closed: `decodeAccFfiArtifact` rejects wrong magic prefix. -/
theorem decodeAccFfiArtifact_rejects_bad_magic {bytes : ByteArray}
    (hbad : bytes.data.toList.take 4 ≠ accFfiArtifactMagicList) :
    (decodeAccFfiArtifact bytes).isOk = false := by
  have hm : ∃ msg, decMagic accFfiArtifactMagicList bytes.data.toList = .error msg := by
    unfold decMagic
    by_cases hlt : bytes.data.toList.length < accFfiArtifactMagicList.length
    · exact ⟨_, ite_eq_left hlt⟩
    · have hbne : (bytes.data.toList.take accFfiArtifactMagicList.length != accFfiArtifactMagicList) = true := by
        simp only [bne_iff_ne, accFfiArtifactMagicList] at *
        exact hbad
      exact ⟨_, by rw [ite_eq_right hlt, ite_eq_left hbne]⟩
  obtain ⟨msg, hm⟩ := hm
  unfold decodeAccFfiArtifact decArtifactPrefix
  simp only [bind, Except.bind, hm]
  rfl

/-! ## Wire Registration & Disjointness Against `Ix.TagRegistry`, `Ix.Claim.de`, and `UnifiedBinaryCertV1` -/

/-- `[0xE8, 0x11]` (`accFfiClaim`) and `[0xE9, 0x17]` (`accFfiArtifact`) match their
registered `Ix.TagRegistry.ObjectTag` slots and do not collide with any of the other
91 allocated `Ix.TagRegistry.ObjectTag` wire encodings. -/
theorem accFfi_tags_registered_and_disjoint :
    Ix.TagRegistry.ObjectTag.accFfiClaim.wireBytes = accFfiClaimTag ∧
    Ix.TagRegistry.ObjectTag.accFfiArtifact.wireBytes = accFfiArtifactTag ∧
    (Ix.TagRegistry.ObjectTag.all.all fun t =>
      (t == .accFfiClaim || t.wireBytes != accFfiClaimTag) &&
      (t == .accFfiArtifact || t.wireBytes != accFfiArtifactTag)) = true := by
  exact ⟨rfl, rfl, by decide⟩

private theorem encodeAccFfiClaim_size_ge4 (c : AccFfiClaim) :
    4 ≤ (encodeAccFfiClaim c).size := by
  change 4 ≤ (encClaimList c).toArray.size
  rw [List.size_toArray]
  unfold encClaimList accFfiClaimMagicList
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem encodeAccFfiClaim_b0 (c : AccFfiClaim) :
    (encodeAccFfiClaim c).data[0]'(Nat.lt_of_lt_of_le (by decide) (encodeAccFfiClaim_size_ge4 c)) = 0xE8 := by
  unfold encodeAccFfiClaim encClaimList accFfiClaimMagicList
  simp

private theorem encodeAccFfiClaim_b1 (c : AccFfiClaim) :
    (encodeAccFfiClaim c).data[1]'(Nat.lt_of_lt_of_le (by decide) (encodeAccFfiClaim_size_ge4 c)) = 0x11 := by
  unfold encodeAccFfiClaim encClaimList accFfiClaimMagicList
  simp

private theorem encodeAccFfiClaim_b2 (c : AccFfiClaim) :
    (encodeAccFfiClaim c).data[2]'(Nat.lt_of_lt_of_le (by decide) (encodeAccFfiClaim_size_ge4 c)) = 0x00 := by
  unfold encodeAccFfiClaim encClaimList accFfiClaimMagicList
  simp

private theorem encodeAccFfiClaim_b3 (c : AccFfiClaim) :
    (encodeAccFfiClaim c).data[3]'(Nat.lt_of_lt_of_le (by decide) (encodeAccFfiClaim_size_ge4 c)) = 0x06 := by
  unfold encodeAccFfiClaim encClaimList accFfiClaimMagicList
  simp

private theorem encodeAccFfiArtifact_size_ge4 (a : AccFfiArtifact) :
    4 ≤ (encodeAccFfiArtifact a).size := by
  change 4 ≤ (encArtifactList a).toArray.size
  rw [List.size_toArray]
  unfold encArtifactList accFfiArtifactMagicList
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem encodeAccFfiArtifact_b0 (a : AccFfiArtifact) :
    (encodeAccFfiArtifact a).data[0]'(Nat.lt_of_lt_of_le (by decide) (encodeAccFfiArtifact_size_ge4 a)) = 0xE9 := by
  unfold encodeAccFfiArtifact encArtifactList accFfiArtifactMagicList
  simp

private theorem encodeAccFfiArtifact_b1 (a : AccFfiArtifact) :
    (encodeAccFfiArtifact a).data[1]'(Nat.lt_of_lt_of_le (by decide) (encodeAccFfiArtifact_size_ge4 a)) = 0x17 := by
  unfold encodeAccFfiArtifact encArtifactList accFfiArtifactMagicList
  simp

private theorem encodeAccFfiArtifact_b2 (a : AccFfiArtifact) :
    (encodeAccFfiArtifact a).data[2]'(Nat.lt_of_lt_of_le (by decide) (encodeAccFfiArtifact_size_ge4 a)) = 0x00 := by
  unfold encodeAccFfiArtifact encArtifactList accFfiArtifactMagicList
  simp

private theorem encodeAccFfiArtifact_b3 (a : AccFfiArtifact) :
    (encodeAccFfiArtifact a).data[3]'(Nat.lt_of_lt_of_le (by decide) (encodeAccFfiArtifact_size_ge4 a)) = 0x06 := by
  unfold encodeAccFfiArtifact encArtifactList accFfiArtifactMagicList
  simp

/-- `Ix.TagRegistry.peekHeader` decodes `encodeAccFfiClaim` directly to the registered
`Ix.TagRegistry.ObjectTag.accFfiClaim` slot (`[0xE8, 0x11, 0x00, 0x06]`). -/
theorem accFfiClaim_peekHeader_registered (c : AccFfiClaim) :
    Ix.TagRegistry.peekHeader (encodeAccFfiClaim c) =
      .ok ⟨.accFfiClaim, some Ix.IxVersion.current, 4, none⟩ := by
  have hsz := encodeAccFfiClaim_size_ge4 c
  have h0 : 0 < (encodeAccFfiClaim c).size := by omega
  have h1 : 1 < (encodeAccFfiClaim c).size := by omega
  have h2 : 2 < (encodeAccFfiClaim c).size := by omega
  have h3 : 3 < (encodeAccFfiClaim c).size := by omega
  have g0 : (encodeAccFfiClaim c)[0]'h0 = 0xE8 := encodeAccFfiClaim_b0 c
  have g1 : (encodeAccFfiClaim c)[1]'h1 = 0x11 := encodeAccFfiClaim_b1 c
  have g2 : (encodeAccFfiClaim c)[2]'h2 = 0x00 := encodeAccFfiClaim_b2 c
  have g3 : (encodeAccFfiClaim c)[3]'h3 = 0x06 := encodeAccFfiClaim_b3 c
  unfold Ix.TagRegistry.peekHeader Ix.IxVersion.ofBytesAt?
  simp [h0, h1, h3, g0, g1, g2, g3,
    Ix.TagRegistry.isFrozenCoreNibble, Ix.TagRegistry.decodeE8?,
    Ix.TagRegistry.ObjectTag.isTestOnly, Ix.TagRegistry.ObjectTag.carriesIxVersion,
    Ix.TagRegistry.ObjectTag.securityLevel?, Ix.TagRegistry.ObjectTag.toCryptoPayloadTag?,
    Ix.IxVersion.validateProduction, Ix.IxVersion.current,
    Ix.IxVersion.MAJOR_CURRENT, Ix.IxVersion.MINOR_CURRENT, Ix.IxVersion.MAJOR_DEV]

/-- `Ix.TagRegistry.peekHeader` decodes `encodeAccFfiArtifact` directly to the registered
`Ix.TagRegistry.ObjectTag.accFfiArtifact` slot (`[0xE9, 0x17, 0x00, 0x06]`). -/
theorem accFfiArtifact_peekHeader_registered (a : AccFfiArtifact) :
    Ix.TagRegistry.peekHeader (encodeAccFfiArtifact a) =
      .ok ⟨.accFfiArtifact, some Ix.IxVersion.current, 4, none⟩ := by
  have hsz := encodeAccFfiArtifact_size_ge4 a
  have h0 : 0 < (encodeAccFfiArtifact a).size := by omega
  have h1 : 1 < (encodeAccFfiArtifact a).size := by omega
  have h2 : 2 < (encodeAccFfiArtifact a).size := by omega
  have h3 : 3 < (encodeAccFfiArtifact a).size := by omega
  have g0 : (encodeAccFfiArtifact a)[0]'h0 = 0xE9 := encodeAccFfiArtifact_b0 a
  have g1 : (encodeAccFfiArtifact a)[1]'h1 = 0x17 := encodeAccFfiArtifact_b1 a
  have g2 : (encodeAccFfiArtifact a)[2]'h2 = 0x00 := encodeAccFfiArtifact_b2 a
  have g3 : (encodeAccFfiArtifact a)[3]'h3 = 0x06 := encodeAccFfiArtifact_b3 a
  unfold Ix.TagRegistry.peekHeader Ix.IxVersion.ofBytesAt?
  simp [h0, h1, h3, g0, g1, g2, g3,
    Ix.TagRegistry.isFrozenCoreNibble, Ix.TagRegistry.decodeE9?,
    Ix.TagRegistry.ObjectTag.isTestOnly, Ix.TagRegistry.ObjectTag.carriesIxVersion,
    Ix.TagRegistry.ObjectTag.bank,
    Ix.TagRegistry.ObjectTag.securityLevel?, Ix.TagRegistry.ObjectTag.toCryptoPayloadTag?,
    Ix.IxVersion.validateProduction, Ix.IxVersion.current,
    Ix.IxVersion.MAJOR_CURRENT, Ix.IxVersion.MINOR_CURRENT, Ix.IxVersion.MAJOR_DEV]

/-- **Disjointness from `UnifiedBinaryCertV1` (`E9 09`)**: no encoded `AccFfiClaim` (`E8 11`)
can ever parse as a `UnifiedBinaryCertV1`. -/
theorem accFfiClaim_disjoint_from_unifiedBinaryCert (c : AccFfiClaim) :
    (IxCC.Recheck.BinaryCert.decodeUnifiedV1 (encodeAccFfiClaim c)).isOk = false := by
  have hsz := encodeAccFfiClaim_size_ge4 c
  have hb0 := encodeAccFfiClaim_b0 c
  unfold IxCC.Recheck.BinaryCert.decodeUnifiedV1
  have hnotlt : ¬ (encodeAccFfiClaim c).size < 2 := by omega
  simp only [hnotlt, ↓reduceDIte, hb0]
  rfl

/-- **Disjointness from `UnifiedBinaryCertV1` (`E9 09`)**: no encoded `AccFfiArtifact` (`E9 17`)
can ever parse as a `UnifiedBinaryCertV1`. -/
theorem accFfiArtifact_disjoint_from_unifiedBinaryCert (a : AccFfiArtifact) :
    (IxCC.Recheck.BinaryCert.decodeUnifiedV1 (encodeAccFfiArtifact a)).isOk = false := by
  have hsz := encodeAccFfiArtifact_size_ge4 a
  have hb0 := encodeAccFfiArtifact_b0 a
  have hb1 := encodeAccFfiArtifact_b1 a
  unfold IxCC.Recheck.BinaryCert.decodeUnifiedV1
  have hnotlt : ¬ (encodeAccFfiArtifact a).size < 2 := by omega
  simp only [hnotlt, ↓reduceDIte, hb0, hb1]
  rfl

/-- Mutual disjointness between `AccFfiClaim` (`E8 11`) and `AccFfiArtifact` (`E9 17`). -/
theorem accFfiClaim_disjoint_from_artifact (c : AccFfiClaim) :
    (decodeAccFfiArtifact (encodeAccFfiClaim c)).isOk = false := by
  apply decodeAccFfiArtifact_rejects_bad_magic
  unfold encodeAccFfiClaim encClaimList accFfiClaimMagicList accFfiArtifactMagicList
  simp

theorem accFfiArtifact_disjoint_from_claim (a : AccFfiArtifact) :
    (decodeAccFfiClaim (encodeAccFfiArtifact a)).isOk = false := by
  have hm : decMagic accFfiClaimMagicList (encodeAccFfiArtifact a).data.toList =
      .error "acc-ffi codec: invalid magic header" := by
    unfold decMagic encodeAccFfiArtifact encArtifactList accFfiClaimMagicList accFfiArtifactMagicList
    simp
  unfold decodeAccFfiClaim decClaimPrefix
  simp only [bind, Except.bind, hm]
  rfl

private theorem getU8_eval (bs : ByteArray) (i : Nat) (hi : i < bs.size) :
    _root_.Ixon.getU8.run { idx := i, bytes := bs } =
      EStateM.Result.ok (bs.data[i]'hi) { idx := i + 1, bytes := bs } := by
  unfold _root_.Ixon.getU8
  simp only [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, get, set, getThe,
    MonadState.get, MonadStateOf.get, MonadStateOf.set,
    EStateM.get, EStateM.set, hi, ↓reduceIte, getElem!_pos bs i hi]
  rfl

private theorem getTagN4_rung2_eval (bs : ByteArray) (h0 : 0 < bs.size) (h1 : 1 < bs.size)
    (b0 b1 : UInt8) (hb0 : bs.data[0]'h0 = b0) (hb1 : bs.data[1]'h1 = b1)
    (hge : ¬ (b0.toNat % 16 < 8)) (hlt : b0.toNat % 16 - 8 < 4) :
    (_root_.Ixon.getTagN 4).run { idx := 0, bytes := bs } =
      EStateM.Result.ok
        { flag := (b0.toNat / 16).toUInt8,
          value := (_root_.Ixon.tagNEnd1 4 + (b0.toNat % 16 - 8) * 256 + b1.toNat).toUInt64 }
        { idx := 2, bytes := bs } := by
  unfold _root_.Ixon.getTagN
  simp only [EStateM.run, bind, EStateM.bind, pure]
  have g0 : _root_.Ixon.getU8 { idx := 0, bytes := bs } =
      EStateM.Result.ok b0 { idx := 1, bytes := bs } := by
    rw [← hb0]; exact getU8_eval bs 0 h0
  have g1 : _root_.Ixon.getU8 { idx := 1, bytes := bs } =
      EStateM.Result.ok b1 { idx := 2, bytes := bs } := by
    rw [← hb1]; exact getU8_eval bs 1 h1
  rw [g0]
  dsimp only
  have h1' : ¬ (b0.toNat % 2 ^ (8 - 4) < 2 ^ (8 - 4 - 1)) := hge
  have h2' : b0.toNat % 2 ^ (8 - 4) - 2 ^ (8 - 4 - 1) < 2 ^ (8 - 4 - 2) := hlt
  simp only [h1', h2', ↓reduceIte, EStateM.bind, EStateM.pure]
  rw [g1]

/-- **Disjointness from `Ix.Claim.de`**: no encoded `AccFfiClaim` (`E8 11 00 06`) can ever
parse as an `Ix.Claim` (tag `E8 11` reads byte 2 = `0x00 ≠ Ixon.Env.OBJECT_FORMAT`). -/
theorem accFfiClaim_disjoint_from_ixClaim (c : AccFfiClaim) :
    (Ix.Claim.de (encodeAccFfiClaim c)).isOk = false := by
  have hsz := encodeAccFfiClaim_size_ge4 c
  have h0 : 0 < (encodeAccFfiClaim c).size := by omega
  have h1 : 1 < (encodeAccFfiClaim c).size := by omega
  have h2 : 2 < (encodeAccFfiClaim c).size := by omega
  have ht : _root_.Ixon.getTagN 4 { idx := 0, bytes := encodeAccFfiClaim c } =
      EStateM.Result.ok
        { flag := ((0xE8 : UInt8).toNat / 16).toUInt8,
          value := (_root_.Ixon.tagNEnd1 4 + ((0xE8 : UInt8).toNat % 16 - 8) * 256 + (0x11 : UInt8).toNat).toUInt64 }
        { idx := 2, bytes := encodeAccFfiClaim c } :=
    getTagN4_rung2_eval (encodeAccFfiClaim c) h0 h1 0xE8 0x11
      (encodeAccFfiClaim_b0 c) (encodeAccFfiClaim_b1 c) (by decide) (by decide)
  have g2 : _root_.Ixon.getU8 { idx := 2, bytes := encodeAccFfiClaim c } =
      EStateM.Result.ok 0x00 { idx := 3, bytes := encodeAccFfiClaim c } := by
    rw [← encodeAccFfiClaim_b2 c]; exact getU8_eval (encodeAccFfiClaim c) 2 h2
  have hget : Ix.Claim.get.run { idx := 0, bytes := encodeAccFfiClaim c } =
      EStateM.Result.error
        s!"claim: unsupported object format {(0x00 : UInt8)}, expected {Ixon.Env.OBJECT_FORMAT} — regenerate the claim"
        { idx := 3, bytes := encodeAccFfiClaim c } := by
    unfold Ix.Claim.get
    simp only [EStateM.run, bind, EStateM.bind]
    rw [ht]
    dsimp only
    have hfl : (((0xE8 : UInt8).toNat / 16).toUInt8 != Ix.Claim.FLAG_CLAIM) = false := by decide
    have hret : ((_root_.Ixon.tagNEnd1 4 + ((0xE8 : UInt8).toNat % 16 - 8) * 256 + (0x11 : UInt8).toNat).toUInt64 ==
        Ix.Claim.VARIANT_RESOURCE_CLAIM_RETIRED) = false := by decide
    simp only [hfl, hret, Bool.false_eq_true, ↓reduceIte]
    unfold Ix.Claim.getScope
    simp only [bind, EStateM.bind]
    rw [g2]
    dsimp only
    have hfmt : ((0x00 : UInt8) == Ixon.Env.OBJECT_FORMAT) = false := by decide
    simp only [hfmt, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      EStateM.throw, EStateM.bind]
  unfold Ix.Claim.de _root_.Ixon.runGetExact
  rw [hget]
  rfl

/-- **Disjointness from `Ix.Claim.de`**: no encoded `AccFfiArtifact` (`E9 17 00 06`) can ever
parse as an `Ix.Claim` (tag `E9 17` reads byte 2 = `0x00 ≠ Ixon.Env.OBJECT_FORMAT`). -/
theorem accFfiArtifact_disjoint_from_ixClaim (a : AccFfiArtifact) :
    (Ix.Claim.de (encodeAccFfiArtifact a)).isOk = false := by
  have hsz := encodeAccFfiArtifact_size_ge4 a
  have h0 : 0 < (encodeAccFfiArtifact a).size := by omega
  have h1 : 1 < (encodeAccFfiArtifact a).size := by omega
  have h2 : 2 < (encodeAccFfiArtifact a).size := by omega
  have ht : _root_.Ixon.getTagN 4 { idx := 0, bytes := encodeAccFfiArtifact a } =
      EStateM.Result.ok
        { flag := ((0xE9 : UInt8).toNat / 16).toUInt8,
          value := (_root_.Ixon.tagNEnd1 4 + ((0xE9 : UInt8).toNat % 16 - 8) * 256 + (0x17 : UInt8).toNat).toUInt64 }
        { idx := 2, bytes := encodeAccFfiArtifact a } :=
    getTagN4_rung2_eval (encodeAccFfiArtifact a) h0 h1 0xE9 0x17
      (encodeAccFfiArtifact_b0 a) (encodeAccFfiArtifact_b1 a) (by decide) (by decide)
  have g2 : _root_.Ixon.getU8 { idx := 2, bytes := encodeAccFfiArtifact a } =
      EStateM.Result.ok 0x00 { idx := 3, bytes := encodeAccFfiArtifact a } := by
    rw [← encodeAccFfiArtifact_b2 a]; exact getU8_eval (encodeAccFfiArtifact a) 2 h2
  have hget : Ix.Claim.get.run { idx := 0, bytes := encodeAccFfiArtifact a } =
      EStateM.Result.error
        s!"claim: unsupported object format {(0x00 : UInt8)}, expected {Ixon.Env.OBJECT_FORMAT} — regenerate the claim"
        { idx := 3, bytes := encodeAccFfiArtifact a } := by
    unfold Ix.Claim.get
    simp only [EStateM.run, bind, EStateM.bind]
    rw [ht]
    dsimp only
    have hfl : (((0xE9 : UInt8).toNat / 16).toUInt8 != Ix.Claim.FLAG_CLAIM) = false := by decide
    have hret : ((_root_.Ixon.tagNEnd1 4 + ((0xE9 : UInt8).toNat % 16 - 8) * 256 + (0x17 : UInt8).toNat).toUInt64 ==
        Ix.Claim.VARIANT_RESOURCE_CLAIM_RETIRED) = false := by decide
    simp only [hfl, hret, Bool.false_eq_true, ↓reduceIte]
    unfold Ix.Claim.getScope
    simp only [bind, EStateM.bind]
    rw [g2]
    dsimp only
    have hfmt : ((0x00 : UInt8) == Ixon.Env.OBJECT_FORMAT) = false := by decide
    simp only [hfmt, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      EStateM.throw, EStateM.bind]
  unfold Ix.Claim.de _root_.Ixon.runGetExact
  rw [hget]
  rfl

end IxCC.Argument.AccFfi
